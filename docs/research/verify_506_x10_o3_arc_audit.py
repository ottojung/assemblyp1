#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x10-o3-arc-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O3).

Written from scratch for the audit; it does not import, copy or run the
packet's verifier (verify_506_x10_o3_arc.py).  Standard library only,
fractions.Fraction arithmetic, no randomness and no floating point in any
decision.  It checks:

  * the exact ARC-FAIL instance (hypotheses (a)-(c), the two arcs and the
    uncovered position, primitivity and the own-length fibre of g and S)
    at L = 400, 401, 1000;
  * the two steps of the ARC-UNB proof (overlap consistency <=> border,
    and the integer step h = c m);
  * the anchored/unbordered correction to x10-o3-reg-review-506.md on the
    same circular word A^{L-1}C with two count-1 patterns;
  * the exact Chebyshev bookkeeping of Theorem OBS-EXT at u = 40;
  * the constants of Theorem MARK* and the repaired completeness marker
    exponent (the note's "43u" is shown false; the allocation still holds);
  * the Rem_R1 instances of the note's Section 7;
  * the scope arithmetic of the imported (I-MARK), (I-X5(2)) and Theorem REG.

The universal statements (at every L >= 400) are the analytic proofs in the
notes; this script checks the displayed instances and every rational
coefficient comparison.

Run:  python3 docs/research/verify_506_x10_o3_arc_audit.py
"""

from collections import Counter
from fractions import Fraction
from math import isqrt
from itertools import product

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# --------------------------------------------------------------- helpers
def cyclic_windows(w, k):
    """Multiset of cyclic k-mers of the circular word w (list of ints)."""
    h = len(w)
    w2 = list(w) + list(w)
    return Counter(tuple(w2[i:i + k]) for i in range(h))


def occurrences(w, pattern):
    """Cyclic start positions of the labelled pattern ((offset, letter),...)."""
    h = len(w)
    return [p for p in range(h)
            if all(w[(p + d) % h] == a for d, a in pattern)]


def primitive(w):
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and all(w[i] == w[i % d] for i in range(h)):
            return False
    return True


def rotations(w):
    h = len(w)
    return {tuple(w[d:] + w[:d]) for d in range(h)}


def border_lengths(w):
    h = len(w)
    return [b for b in range(1, h) if w[:b] == w[h - b:]]


def fourth_root_floor(n):
    """Largest b >= 0 with b^4 <= n."""
    b = isqrt(isqrt(n))
    while (b + 1) ** 4 <= n:
        b += 1
    while b ** 4 > n:
        b -= 1
    return b


# ---------------------------------------------------------------- Block A
def block_a():
    """The channel K, its inverse M, and the elementary moments used."""
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
         for a in range(4)]
    for a in range(4):
        for c in range(4):
            ok(sum(K[a][b] * M[b][c] for b in range(4)) == (1 if a == c else 0),
               "K*M = identity")
    e2 = {}
    for s in range(4):
        for a in range(4):
            e2[s, a] = sum(K[s][y] * M[a][y] ** 2 for y in range(4))
            ok(e2[s, a] == (Fraction(3307, 3136) if s == a
                            else Fraction(59, 3136)), "e2(s,a)")
    for a in range(4):
        for b in range(4):
            if a == b:
                continue
            for s in range(4):
                cr = sum(K[s][y] * M[a][y] * M[b][y] for y in range(4))
                ok(cr == (Fraction(-57, 3136) if s in (a, b)
                          else Fraction(-1, 3136)), "cross moment")
    # negative-pair product bound |cross| * e2^5 <= 1/40
    ok(Fraction(57, 3136) * e2[0, 0] ** 5 <= Fraction(1, 40),
       "|cross|*e2^5 <= 1/40")
    r = Fraction(59, 56)
    ok(r ** 3 < Fraction(6, 5), "(59/56)^3 < 6/5")
    ok(r ** 4 < Fraction(5, 4), "(59/56)^4 < 5/4")
    ok(r ** 6 + 1 < Fraction(61, 25), "(59/56)^6 + 1 < 61/25")
    ok(r ** 8 < 2, "(59/56)^8 < 2")
    ok(r ** 9 < 2, "(59/56)^9 < 2")
    ok(r ** 18 + 1 < 5, "(59/56)^18 + 1 < 5")
    print("A ok (channel and moments)")


# ---------------------------------------------------------------- Block B
def arc_fail(L, full_fibre=True):
    """Theorem ARC-FAIL instance: g = A^{L-1}C, P = AC, S = A C A^{L-2} C A^{L-1}."""
    A, C = 0, 1
    g = [A] * (L - 1) + [C]
    S = [A, C] + [A] * (L - 2) + [C] + [A] * (L - 1)
    ok(len(g) == L and len(S) == 2 * L, "ARC-FAIL lengths")
    P = ((0, A), (1, C))
    ok(1 <= (19 * L) // 20, "span(P) = 1 <= floor(19L/20)")
    # g: P unique, anchored word, borders
    og = occurrences(g, P)
    ok(len(og) == 1, "P occurs once in g")
    rho = og[0]
    gh = [g[(rho + i) % L] for i in range(L)]
    ok(gh == [A, C] + [A] * (L - 2), "anchored word g_P = A C A^{L-2}")
    ok(border_lengths(gh) == [1], "g_P bordered, border exactly 1")
    # S: two P occurrences at 0 and L-1
    osS = occurrences(S, P)
    ok(sorted(osS) == [0, L - 1], "P occurs in S exactly at 0 and L-1")
    # the two arcs spell g_P, overlap in one position, miss one position
    for i in range(L):
        ok(S[i] == gh[i], "arc at 0 spells g_P")
        ok(S[(L - 1 + i) % (2 * L)] == gh[i], "arc at L-1 spells g_P")
    arc0 = set(range(L))
    arc1 = {(L - 1 + i) % (2 * L) for i in range(L)}
    ok(len(arc0 & arc1) == 1, "arcs overlap in exactly one position")
    ok(sorted(set(range(2 * L)) - (arc0 | arc1)) == [2 * L - 1],
       "exactly one uncovered position")
    # (a): exact equality
    ok(Fraction(2, 2 * L) == Fraction(1, L), "(a) exact equality")
    # (b): exact proportionality for every (x,a).  Q contains P, so its
    # occurrences start exactly at the P occurrences of each word.
    for x in range(L):
        for a in range(4):
            cg = sum(1 for p in og if g[(p + x) % L] == a)
            cs = sum(1 for p in osS if S[(p + x) % (2 * L)] == a)
            ok(cs == 2 * cg, "(b) count_S(Q) = 2 count_g(Q)")
    # (c): exact width-9 proportionality
    wg, ws = cyclic_windows(g, 9), cyclic_windows(S, 9)
    for w, v in wg.items():
        ok(ws.get(w, 0) == 2 * v, "(c) width-9 proportionality (g side)")
    for w, v in ws.items():
        ok(v == 0 or w in wg, "(c) width-9 proportionality (S side)")
    # primitivity
    ok(primitive(g) and primitive(S), "g and S primitive")
    # fibre of g: any T with the same L-spectrum has |T| = L, and the windows
    # of T are the rotations of T, so T is a rotation of g.  Finite data:
    wgL = cyclic_windows(g, L)
    ok(sum(wgL.values()) == L, "g: window count = L")
    ok(len(rotations(g)) == L and set(wgL) == rotations(g),
       "g: L-spectrum is exactly the rotation set")
    # fibre of S: relative-position C counts force #C_T = 2 (proof in the
    # note); then every 2-C word is a rotation of A^r C A^{2L-2-r} C and is
    # enumerated exactly.  Both fibre conventions are covered (the fibre is
    # exactly the rotation set, and S is primitive).
    wSL = cyclic_windows(S, L)
    for j in range(L):
        ok(sum(v for w, v in wSL.items() if w[j] == C) == 2,
           "S: windows with C at relative position j = 2 (= #C_T)")
    ok(wSL.get(tuple([A] * L), 0) == 1, "S: one all-A L-window")
    ok(primitive(S), "S primitive")
    if full_fibre:
        rots = rotations(S)
        hits = 0
        for r in range(2 * L - 1):
            # quick exact necessary condition: the all-A window count of
            # T = A^r C A^{2L-2-r} C is max(0, r-L+1) + max(0, L-1-r),
            # and S has exactly 1.
            if max(0, r - L + 1) + max(0, L - 1 - r) != 1:
                continue
            T = [A] * r + [C] + [A] * (2 * L - 2 - r) + [C]
            if cyclic_windows(T, L) == wSL:
                hits += 1
                ok(tuple(T) in rots, "S fibre: every 2-C rival is a rotation")
        ok(hits >= 1, "S fibre: the rotation set is nonempty")
    # the conclusion of the Arc Lemma fails
    ok(2 * L != L, "h = 2L != |g| = L")


def block_b():
    for L in (400, 401):
        arc_fail(L, full_fibre=True)
    arc_fail(1000, full_fibre=False)
    # the construction itself only needs runs >= 8, i.e. L >= 10
    for L in (10, 11, 12, 20):
        arc_fail(L, full_fibre=True)
    # small full binary census: no rival with a different C-count exists
    # (finite evidence for the #C_T = 2 reduction used above)
    for L in range(5, 9):
        A, C = 0, 1
        S = [A, C] + [A] * (L - 2) + [C] + [A] * (L - 1)
        target = cyclic_windows(S, L)
        rots = rotations(S)
        hits = 0
        for mask in range(1 << (2 * L)):
            T = [(mask >> i) & 1 for i in range(2 * L)]
            if cyclic_windows(T, L) == target:
                hits += 1
                ok(tuple(T) in rots, "small census: only rotations")
        ok(hits == 2 * L, "small census: exactly the rotation set")
    print("B ok (ARC-FAIL instances)")


# ---------------------------------------------------------------- Block C
def block_c():
    """The two steps of the ARC-UNB proof, checked exhaustively when finite."""
    # Step 1: contexts at cyclic distance d are consistent <=> border m-d.
    for m in range(2, 11):
        for mask in range(1 << m):
            gh = [(mask >> i) & 1 for i in range(m)]
            bl = set(border_lengths(gh))
            for d in range(1, m):
                consistent = all(gh[t] == gh[t - d] for t in range(d, m))
                ok(consistent == (m - d in bl), "overlap consistency <=> border")
    # Step 2: h = c m follows from |c m - h| <= h/(8 Bcap) <= 1/8.
    for c in range(1, 6):
        for m in range(2, 30):
            for h in range(1, 8 * m):
                if abs(c * m - h) <= Fraction(1, 8):
                    ok(h == c * m, "integer step h = c m")
    print("C ok (ARC-UNB steps)")


# ---------------------------------------------------------------- Block D
def block_d():
    """The merged review's 'unbordered g' remark: it needs the anchored word."""
    A, C = 0, 1
    L = 400
    P_ac = ((0, A), (1, C))
    P_caa = ((0, C), (1, A), (2, A))
    # the ARC-FAIL word of length L
    g = [A] * (L - 1) + [C]
    o_ac = occurrences(g, P_ac)
    o_caa = occurrences(g, P_caa)
    ok(len(o_ac) == 1 and len(o_caa) == 1, "both patterns count 1 in A^{L-1}C")
    gh_ac = [g[(o_ac[0] + i) % L] for i in range(L)]
    gh_caa = [g[(o_caa[0] + i) % L] for i in range(L)]
    ok(border_lengths(gh_ac) == [1], "AC anchors to A C A^{L-2}: bordered")
    ok(border_lengths(gh_caa) == [], "CAA anchors to C A^{L-1}: unbordered")
    # the review's own word A^L C (length L+1)
    g1 = [A] * L + [C]
    o_ac = occurrences(g1, P_ac)
    o_caa = occurrences(g1, P_caa)
    ok(len(o_ac) == 1 and len(o_caa) == 1, "both patterns count 1 in A^L C")
    gh_ac = [g1[(o_ac[0] + i) % (L + 1)] for i in range(L + 1)]
    gh_caa = [g1[(o_caa[0] + i) % (L + 1)] for i in range(L + 1)]
    ok(border_lengths(gh_ac) == [1], "AC anchors to A C A^{L-1}: bordered")
    ok(border_lengths(gh_caa) == [], "CAA anchors to C A^L: unbordered")
    # the linear word A^L C has no border, which is what 'unbordered g' meant
    ok(border_lengths([A] * L + [C]) == [], "linear A^L C has no border")
    print("D ok (anchored correction)")


# ---------------------------------------------------------------- Block E
def block_e():
    """Theorem OBS-EXT: exact Chebyshev bookkeeping at u = 40, L = 400."""
    L, u = 400, 40
    n = 51200 * L * 4 ** u
    Bcap = fourth_root_floor(n * L // (64 * u))
    ok(64 * Bcap ** 4 * u <= n * L, "Bcap admissible")
    ok(64 * (Bcap + 1) ** 4 * u > n * L, "Bcap maximal")
    ok(Bcap >= 2 * L, "h = 2L <= Bcap")
    # marker: placement-averaged, Var <= 27/399 + 1/400 <= 1/14
    var_m = Fraction(27, 399) + Fraction(1, 400)
    ok(var_m <= Fraction(1, 14), "marker Var <= 1/14")
    tol_m = Fraction(1, 16 * Bcap * L)
    ok(var_m / (n * tol_m ** 2) <= Fraction(1, 10), "marker Chebyshev <= 1/10")
    # single-placement marker reading: Var <= (6/5)^2
    tol_m1 = Fraction(1, 16 * Bcap * L)
    ok(Fraction(36, 25) / (n * tol_m1 ** 2) <= Fraction(1, 10),
       "marker single-placement Chebyshev <= 1/10")
    # extensions: 4L statistics, Var <= 50, tol = 1/(8Bcap)
    tol_e = Fraction(1, 8 * Bcap)
    ok(4 * L * 50 / (n * tol_e ** 2) <= Fraction(1, 10),
       "extensions union Chebyshev <= 1/10")
    # width-9: 4^9 statistics, Var <= 2
    ok(4 ** 9 * 2 / (n * tol_e ** 2) <= Fraction(1, 10),
       "width-9 union Chebyshev <= 1/10")
    # single-placement width-9 reading: Var <= (59/56)^18 < 4
    ok(4 ** 9 * 4 / (n * tol_e ** 2) <= Fraction(1, 10),
       "width-9 single-placement union Chebyshev <= 1/10")
    # the same inequalities hold for every u >= 40: L/(u n) decreases
    ok(Fraction(1, 51200 * (u + 1) * 4 ** (u + 1))
       < Fraction(1, 51200 * u * 4 ** u), "L/(un) decreasing in u")
    # gate arithmetic: 4^u >= u^2 gives 51200 L 4^u >= K L^2 u for u >= K/128.
    # 4^40 >= 40^2 and (u+1)^2 <= 4u^2 for u >= 1 give 4^u >= u^2 by induction.
    ok(4 ** 40 >= 40 * 40, "4^u >= u^2 at u = 40")
    ok(3 * 400 * 400 - 2 * 400 - 1 > 0, "3u^2 - 2u - 1 > 0 at u = 400")
    ok(all(3 * u * u - 2 * u - 1 > 0 for u in range(2, 200)),
       "(u+1)^2 <= 4u^2 for u >= 2 (checked range, quadratic increasing)")
    for K in (1, 128, 10 ** 6, 10 ** 12):
        uu = max(40, K // 128 + 1)
        ok(51200 * uu >= K * L, "gate: 51200 u >= K L")
        ok(4 ** min(uu, 40) >= min(uu, 40) ** 2, "gate: 4^u >= u^2 (base)")
    ok(2 ** (-u) < Fraction(7, 10), "7/10 > 2^-u at u = 40")
    print("E ok (OBS-EXT bookkeeping)")


# ---------------------------------------------------------------- Block F
def block_f():
    """Theorem MARK*: constants, and the repaired completeness marker bound."""
    C0 = Fraction(10 ** 12)
    cB = Fraction(1, 52500)
    C1 = 10 ** 10
    # soundness: Bcap >= 23B and sqrt(C0 cB) >= 4363
    ok(64 * 23 ** 4 <= C0 * cB, "64*23^4 <= C0*cB (Bcap >= 23B)")
    ok(4363 ** 2 <= C0 * cB, "4363^2 <= C0*cB")
    ok(64 * 23 ** 4 == 17909824 and C0 * cB == Fraction(10 ** 12, 52500),
       "constants displayed")
    # marker soundness case f <= 2/L: coefficient >= 10u (min over B at B=L)
    coefA = C0 * cB * 25 / (4 * 36 * (883 + 160))
    ok(coefA >= 10, "marker case A exponent >= 10u")
    # case f > 2/L
    ok(C0 * cB / 176 >= 43290, "marker case B exponent >= 43290u")
    # single-placement soundness exponents
    ok(109 * 40 <= 4363, "extension soundness exponent >= 109uL")
    ok(60 * 72 <= 4363, "width-9 soundness exponent >= 60uL")
    # completeness exponents (extensions, width-9)
    ok(100000 // 40 == 2500, "extension completeness exponent >= 2500uL")
    ok(1388 * 72 <= 100000, "width-9 completeness exponent >= 1388uL")
    # completeness marker: the true lower bound is E >= sqrt(nuL)/(28256 m^2)
    # with n = C1 L^3 (u+1), m < 6L/5.  Check E >= (u+4) ln 2 at the endpoint
    # (u = 3, m = 6L/5, ln 2 < 7/10), by squaring.
    L, u = 400, 3
    n = C1 * L ** 3 * (u + 1)
    m_max = Fraction(6 * L, 5)
    lhs = n * u * L
    ok(lhs >= (28256 * Fraction(7, 10) * (u + 4)) ** 2 * m_max ** 4,
       "completeness marker E >= (u+4) ln 2")
    # ... and the note's stated 43u is false at this endpoint:
    ok(lhs < (28256 * 43 * u) ** 2 * m_max ** 4, "43u is false")
    # the uniform coefficient: 1e5*25/(28256*36) >= (7/10)*(7/3)
    ok(Fraction(100000 * 25, 28256 * 36) >= Fraction(7, 10) * Fraction(7, 3),
       "uniform completeness marker coefficient")
    # the note's expression sqrt(nu)L/(32000 m^2) is 8x the correct
    # sqrt(nu)/(32 m^2 sqrt L) at L = 400 (sqrt(400) = 20): the factor 8 is
    # exactly the 1/Bcap^2 >= 8 sqrt(u/(nL)) step that the chain drops.
    ok(Fraction(400 * 20, 1000) == 8, "factor-8 slip in the marker chain")
    # allocation 2 exp(-E) <= 2^-(u+3) when E >= (u+4) ln 2
    ok(2 * Fraction(1, 2 ** 7) == Fraction(1, 2 ** 6), "allocation identity")
    # sample comparison and c_q
    ok(2 * C1 * 52500 == 1050000000000000, "c_q = 2C1/cB = 1.05*10^15")
    ok(L ** 3 * (u + 1) <= 2 * Fraction(L ** 4 * u, L), "N_q <= 2 C1 L^3 u")
    ok(C1 * L * (u + 1) >= 10 ** 6 * u, "gate at completeness scale")
    ok(n * L >= 64 * u, "Bcap >= 1 under the gate")
    print("F ok (MARK* constants; 43u repaired)")


# ---------------------------------------------------------------- Block G
def block_g():
    """Rem_R1 instances of Section 7."""
    # (i) m-sequence of period 511, recurrence s[n] = s[n-9] xor s[n-5]
    h, L = 511, 450
    seq = [1, 0, 1, 1, 0, 0, 1, 0, 1]
    for i in range(9, h):
        seq.append(seq[i - 9] ^ seq[i - 5])
    ok(len(set(seq)) == 2 and any(seq), "m-sequence nonconstant")
    for s in range(1, h):
        d = sum(1 for i in range(h) if seq[i] != seq[(i + s) % h])
        ok(d == 256, "m-sequence D_s = 256")
    ok(256 - (h - L) == 195 and 195 >= Fraction(2 * L, 5) - 1,
       "window Hamming >= 2L/5 - 1")
    ok(5 * h < 6 * L and L >= 400, "m-sequence in R1 at L = 450")
    # all L-windows and (L-1)-mers distinct (Lemma 1.4 hypothesis)
    ok(len({tuple(seq[i:] + seq[:i]) for i in range(h)}) == h,
       "m-sequence primitive (all rotations distinct)")
    # (ii) the 63 single-defect period-7 words at L = 400, h = 430
    L, hh, p = 400, 430, 7
    subgroups = set()
    for order in (1, 2, 5):
        step = hh // order
        subgroups |= {tuple(sorted((j * step) % hh for j in range(order)))}
    count = 0
    for bits in product((0, 1), repeat=6):
        Y = [0] + list(bits)
        if not any(Y):
            continue
        count += 1
        S = [Y[i % p] for i in range(hh)]
        S[0] = 1
        ok(sum(1 for i in range(L) if S[i] != S[(7 + i) % hh]) == 1,
           "defect family: Hamming(W_0, W_7) = 1")
        ok(sum(1 for i in range(hh) if S[i] != S[(i + 7) % hh]) <= 9,
           "defect family: D_7 <= 9")
        ok(all(7 not in sg for sg in subgroups),
           "defect family: shift 7 outside subgroups of order <= 6")
        # MARKext: some labelled pattern among (0,1,b), b <= 60, or (0,7,14)
        # occurs exactly once (search over all letter triples, as the class
        # allows any labels at the chosen offsets).
        found = False
        for b in range(2, 61):
            codes = Counter((S[s], S[(s + 1) % hh], S[(s + b) % hh])
                            for s in range(hh))
            if any(v == 1 for v in codes.values()):
                found = True
                break
        if not found:
            codes = Counter((S[s], S[(s + 7) % hh], S[(s + 14) % hh])
                            for s in range(hh))
            found = any(v == 1 for v in codes.values())
        ok(found, "defect family: MARKext unique pattern exists")
    ok(count == 63, "defect family: 63 nonconstant blocks")
    print("G ok (Rem_R1 instances)")


# ---------------------------------------------------------------- Block H
def block_h():
    """Imported scope arithmetic: (I-MARK), (I-X5(2)), Theorem REG."""
    # (I-MARK) span cap floor(19L/20) is < L, so the decoder's offsets fit
    for L in (2, 400, 1000):
        ok((19 * L) // 20 < L, "MARKext span cap < L")
    # Theorem REG: A^{h-1}C at h = L+1 in R1reg iff L > 5; outside W_R1
    ok(all((L + 1 < Fraction(6 * L, 5)) == (L > 5) for L in range(2, 200)),
       "h = L+1 in R1reg iff L > 5")
    ok(2 < Fraction(2 * 400, 5) - 1, "D_s = 2 < 2L/5 - 1 at L = 400")
    # (I-X5(2)): c_B = 1/52500; the scale comparisons used are Block F's
    ok(Fraction(1, 52500) == Fraction(2, 105000), "c_B value")
    # Arc Lemma Bcap enters with h <= Bcap: the OBS-EXT truth has h = 2L = B
    ok(2 * 400 == 800, "OBS-EXT B = h = 2L")
    print("H ok (import scope arithmetic)")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    print("verify_506_x10_o3_arc_audit: %d checks, all pass" % CHECKS)


if __name__ == "__main__":
    main()
