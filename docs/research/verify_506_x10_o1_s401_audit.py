#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-s401-506.md
(#506, milestone 2, leaf O1, gap-map entry E10).

No code reuse from the packet verifier verify_506_x10_o1_s401.py: every
helper below is written for this audit, the de Bruijn cycles are enumerated
as binary necklaces, and the balance predicates are integer
cross-multiplications.  Standard library only; exact integers, Counters and
Fractions; no floating point in any decision; a failing check raises
immediately; the total number of checks is pinned at the end.

Blocks:
  [A] model and branch constants at L = 400: the exact inverse of the read
      matrix (alpha = 59/56, V = 3307/3136), K with minimality, K4, D,
      C_Q(1..3), Qmax = 1021 at C = 2^4149, N_7 at C_eff = C' (pinned,
      ceiling, >= 4D, <= c_eff N*), and the exact V3max boundary;
  [B] the S_401 witness: words, primitivity, bouquet at C W, window
      multiset at m = 2..4, pair balance at every lag for m = 1..3, h, gcd,
      R3, (D);
  [C] the triple-arm product weight: e = 0, d = 1, N = 401, exact Var_P,
      exact threshold < 1, N^2 above it, A3_ann membership;
  [D] the vertex arm: vertex numerators 0/401, the exact 4164745301
      boundary, S_401 separated at the vertex degree, r0 = 3;
  [E] the two-petal vertex-count lemma: S_401 and the exhaustive de Bruijn
      universes B(2,3) (L = 4) and B(2,4) (L = 5), with the separating
      vertex of the proof checked in every instance;
  [F] r0 scope bookkeeping: at L = 400 the triple threshold is < 1, so TB is
      triple-balanced there (the only place the r0 >= 4 bound is audited);
  [G] semantic mutations of this verifier's own predicates.
"""

import itertools
import math
from collections import Counter
from fractions import Fraction

CHECKS = 0
PINNED = 1327


def ck(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit("FAIL: " + label)


def ck_eq(got, want, label):
    ck(got == want, "%s: got %r, want %r" % (label, got, want))


# --------------------------------------------------------------- exact -----

def ceil_div(a, b):
    return -(-a // b)


def ceil_sqrt_fraction(fr):
    num, den = fr.numerator, fr.denominator
    k = math.isqrt(num // den)
    while k * k * den < num:
        k += 1
    while (k - 1) * (k - 1) * den >= num:
        k -= 1
    return k


def ceil_fourth_root(n):
    k = math.isqrt(math.isqrt(n))
    while k ** 4 < n:
        k += 1
    while (k - 1) ** 4 >= n:
        k -= 1
    return k


def matrix_inverse(matrix):
    n = len(matrix)
    aug = [list(row) + [Fraction(int(i == j)) for j in range(n)]
           for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[pivot] = aug[pivot], aug[col]
        scale = aug[col][col]
        aug[col] = [x / scale for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [x - factor * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


# --------------------------------------------------------------- words -----

def cyclic_windows(word, length):
    n = len(word)
    return [tuple(word[(i + j) % n] for j in range(length)) for i in range(n)]


def window_counter(word, length):
    return Counter(cyclic_windows(word, length))


def pair_counter(word, lag):
    n = len(word)
    return Counter((word[i], word[(i + lag) % n]) for i in range(n))


def pattern_count(word, offsets, letters):
    n = len(word)
    return sum(1 for i in range(n)
               if all(word[(i + o) % n] == letter
                      for o, letter in zip(offsets, letters)))


def rotations(word):
    return [word[i:] + word[:i] for i in range(len(word))]


def is_primitive(word):
    n = len(word)
    return all(word != word[:d] * (n // d) for d in range(1, n) if n % d == 0)


def vertex_count(word, read_len):
    return window_counter(word, read_len - 1)


def vertex_balanced(short, ref, read_len):
    """True iff p*count_short(u) == h*count_ref(u) for every (L-1)-mer u."""
    counts_short = vertex_count(short, read_len)
    counts_ref = vertex_count(ref, read_len)
    p, h = len(ref), len(short)
    return all(p * counts_short.get(u, 0) == h * counts_ref.get(u, 0)
               for u in set(counts_short) | set(counts_ref))


def add_counters(*counters):
    total = Counter()
    for counter in counters:
        total.update(counter)
    return total


def scale_counter(counter, factor):
    return Counter({key: factor * value for key, value in counter.items()})


# ----------------------------------------------------------- constants -----

L400 = 400
CPRIME = 1252698796
ALPHA = Fraction(59, 56)
V = Fraction(3307, 3136)
D400 = 4 ** L400

C_WORD = "A" * 397 + "C" + "A" + "C" + "C"
W_WORD = "A" * 397 + "C" + "C" + "A" + "C"
M_LAPS = 17921310237374902377966781967607865937338905871278056212439
H_WIT = (M_LAPS + 1) * 401

V3MAX = 9 * ALPHA ** 6 + Fraction(1, 4)


def var_triple():
    return 9 * ALPHA ** 6 / (L400 - 3) + Fraction(1, 4)


def var_vertex():
    return (L400 - 1) ** 2 * ALPHA ** (2 * (L400 - 1)) / 2 + Fraction(1, 4)


# =================================================================== A =====
def block_A():
    # the read matrix at eps = 1/20 and its exact inverse
    read = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
            for a in range(4)]
    inverse = matrix_inverse(read)
    ck_eq(inverse[0][0], Fraction(59, 56), "A1 alpha is the diagonal of K^-1")
    ck_eq(inverse[0][1], Fraction(-1, 56), "A2 off-diagonal of K^-1")
    ck_eq(read[0][0] - read[0][1], Fraction(14, 15), "A3 lambda")
    v_derived = sum(inverse[0][a] ** 2 * read[0][a] for a in range(4))
    ck_eq(v_derived, Fraction(3307, 3136), "A4 V = sum M(0,a)^2 K(0,a)")
    ck_eq(ALPHA, Fraction(59, 56), "A5 alpha pin")
    ck_eq(V, Fraction(3307, 3136), "A6 V pin")

    k400 = ceil_sqrt_fraction(L400 * L400 * V ** L400)
    ck_eq(k400, 16356417, "A7 K(400)")
    ck(k400 * k400 >= L400 * L400 * V ** L400, "A8 K is sufficient")
    ck((k400 - 1) * (k400 - 1) < L400 * L400 * V ** L400, "A9 K is minimal")
    k4_400 = max(64 * k400, ceil_fourth_root(D400 * k400 * L400))
    ck_eq(k4_400,
          457021018860390896653427120938196211334293993428018143940742737,
          "A10 K4(400)")
    ck_eq(D400, 4 ** 400, "A11 D = 4^400")

    # C_Q and the scheduling maximum
    def k_q(q):
        return 8 * q * q * 16 ** q + 2

    def c_q(q):
        return ceil_div(7 + 56 * 2 ** 14 * k_q(q), 12)

    ck_eq(c_q(1), 9939628, "A12 C_Q(1)")
    ck_eq(c_q(2), 626502316, "A13 C_Q(2)")
    ck_eq(c_q(3), 22548731222, "A14 C_Q(3)")
    ck(c_q(2) < CPRIME, "A15 C_Q(2) < C'")
    ck(c_q(3) > CPRIME, "A16 C_Q(3) > C'")
    c_sel = 2 ** 4149
    ck_eq(c_sel, 2 * 2 ** 4148, "A17 final selector constant")
    ck(125 * 105000 * c_q(1021) <= 2 ** 4148, "A18 Q = 1021 schedules")
    ck(125 * 105000 * c_q(1022) > 2 ** 4148, "A19 Q = 1022 does not")
    ck_eq(c_q(1021), 162581259296095078092753103201814196608155383086686433447523096657835890569780230146658882018609397930689083010870345752419460870343058306479864866871275850708284359596723438094068781539604046590375999618530215916398713457297581600131837859941973045907411830018438550048648829981202898795248336908820949134726787743530611076044628218971480760240148553282384245571114990235041968035770175817247981268149163636142435882581834490630977674023565415984710942186654147224966651371334987183594266720338891460195724616949065327407424299737331179487099932618115900625052102336188284718227668890879168336408291065228655465415560472422719310390688150217347783418398602765145901034283152972110953657503620194888322861536287095405081276010385858864987294738753101466872486450520172368376732161457718854775554947174738293728595602533662015367445691003358903384515765435674446705913278069678158225592035715391690819544201063612897548903639539230917899102333334661650235960823158114258669201687573816868826104028142293155994680964009864836072662031826591651524260472442572229327673280594812715473737707834695798840616196572158012092302371703925273431731714312304296448443811713382920107841728867867912351760532531166942745430601576408912417011865627655645868,
          "A20 C_Q(1021)")

    # N_7 at C_eff = C', B = h, u = 3
    n7 = ceil_div(CPRIME * H_WIT ** 4 * 3, L400)
    ck_eq(n7,
          25059040955337648785385853038284890842266552964228354252530121931938311452112013309441937322243607913552692087261780210958725481345781714958756008700320184690425775057100049499479407030879788897714106086209787088297271118293589023710974720035731891200,
          "A21 N_7 at C_eff = C', B = h, u = 3")
    ck(n7 * L400 >= CPRIME * H_WIT ** 4 * 3, "A22 N_7 is at least the quotient")
    ck((n7 - 1) * L400 < CPRIME * H_WIT ** 4 * 3, "A23 N_7 is the ceiling")
    ck(n7 >= 4 * D400, "A24 N_7 >= 4D")
    ck(Fraction(n7) <= 2 * CPRIME * H_WIT ** 4 * 3 / L400, "A25 N_7 <= c_eff N*")

    # exact V3max boundary
    ck(560 * V3MAX * 178114 <= CPRIME, "A26 V3max boundary holds at 178114")
    ck(560 * V3MAX * 178115 > CPRIME, "A27 V3max boundary fails at 178115")
    ck(560 * V3MAX * L400 < CPRIME, "A28 in particular at L = 400")
    ck(9 * ALPHA ** 6 + Fraction(1, 4) >= var_triple(), "A29 V3max >= Var_P")
    ck_eq(Fraction(4, 60), Fraction(1, 15), "A30 per-group failure")
    ck_eq(Fraction(112, 3 * 560), Fraction(1, 15), "A31 absorption algebra")
    ck(Fraction(1, 2 ** 10) + Fraction(1, 2 ** 7) < Fraction(1, 2 ** 3),
       "A32 soundness sum at u = 3")


# =================================================================== B =====
def block_B():
    ck_eq(len(C_WORD), 401, "B1 |C|")
    ck_eq(len(W_WORD), 401, "B2 |W|")
    ck(is_primitive(C_WORD), "B3 C primitive")
    ck(is_primitive(W_WORD), "B4 W primitive")
    ck(all(w != C_WORD for w in rotations(W_WORD)), "B5 W not a rotation of C")

    one = C_WORD + W_WORD
    ck_eq(len(one), 802, "B6 |CW|")
    windows = window_counter(one, L400)
    ck_eq(len(windows), 802, "B7 all 802 windows distinct")
    ck(all(v == 1 for v in windows.values()), "B8 each window once")

    out_degree = Counter()
    in_degree = Counter()
    for window in windows:
        out_degree[window[:-1]] += 1
        in_degree[window[1:]] += 1
    vertices = set(out_degree) | set(in_degree)
    ck_eq(len(vertices), 801, "B9 801 vertices")
    ck(all(out_degree[u] == in_degree[u] for u in vertices), "B10 in = out")
    branching = [u for u in vertices
                 if out_degree[u] == 2 and in_degree[u] == 2]
    ck_eq(len(branching), 1, "B11 exactly one vertex of degree (2,2)")
    ck(all((out_degree[u], in_degree[u]) == (1, 1)
           for u in vertices if u != branching[0]),
       "B12 all other vertices have degree (1,1)")

    c_windows = window_counter(C_WORD, L400)
    y_windows = windows - c_windows
    ck_eq(len(c_windows), 401, "B12 C windows")
    ck_eq(len(y_windows), 401, "B13 Y windows")
    c_vx = {w[:-1] for w in c_windows} | {w[1:] for w in c_windows}
    y_vx = {w[:-1] for w in y_windows} | {w[1:] for w in y_windows}
    ck_eq(len(c_vx), 401, "B14 V(X)")
    ck_eq(len(y_vx), 401, "B15 V(Y)")
    ck_eq(len(c_vx & y_vx), 1, "B16 exactly one shared vertex")
    ck_eq(c_vx & y_vx, {branching[0]}, "B17 shared vertex is the branching one")

    for laps in (2, 3, 4):
        word = C_WORD * laps + W_WORD
        ck_eq(window_counter(word, L400),
              add_counters(scale_counter(c_windows, laps), y_windows),
              "B18 window multiset at m=%d" % laps)

    for laps in (1, 2, 3):
        word = C_WORD * laps + W_WORD
        h, p = len(word), len(C_WORD)
        for lag in range(L400):
            left = pair_counter(word, lag)
            right = pair_counter(C_WORD, lag)
            ck(all(p * left.get(key, 0) == h * right.get(key, 0)
                   for key in set(left) | set(right)),
               "B19 pair balance at lag %d, m=%d" % (lag, laps))

    ck_eq(H_WIT % 401, 0, "B20 h multiple of p")
    ck_eq((M_LAPS + 1) * 401, H_WIT, "B21 explicit h")
    k400 = ceil_sqrt_fraction(L400 * L400 * V ** L400)
    ck(H_WIT >= k400, "B22 h >= K")
    ck(H_WIT < max(64 * k400, ceil_fourth_root(D400 * k400 * L400)), "B23 h < K4")
    ck(H_WIT ** 4 >= L400 * D400, "B24 h^4 >= L D")
    ck_eq(math.gcd(401, H_WIT - M_LAPS * 401), 401, "B25 gcd(p,h-mp) = 401")


# =================================================================== C =====
OFFSETS = (0, 1, 3)
LETTERS = "CCC"


def block_C():
    e = pattern_count(C_WORD, OFFSETS, LETTERS)
    ck_eq(e, 0, "C1 e(CCC) = 0")
    d_one = pattern_count(C_WORD + W_WORD, OFFSETS, LETTERS)
    ck_eq(d_one, 1, "C2 d^(1) = 1")
    for laps in (1, 2, 3):
        word = C_WORD * laps + W_WORD
        d = pattern_count(word, OFFSETS, LETTERS)
        ck_eq(d, d_one + (laps - 1) * e, "C3 insertion at m=%d" % laps)
        ck_eq(d, 1, "C4 d = 1 at m=%d" % laps)
        ck_eq(abs(401 * d - e * len(word)), 401, "C5 N_P = 401 at m=%d" % laps)
    variance = var_triple()
    ck_eq(variance, Fraction(3440592013777, 12243868844032), "C6 Var_P")
    threshold = 560 * variance * L400 / CPRIME
    ck_eq(threshold, Fraction(430074001722125, 8559084687109820416),
          "C7 exact threshold")
    ck(threshold < 1, "C8 threshold < 1")
    ck(Fraction(401 ** 2) >= threshold, "C9 N_P^2 above the threshold")
    ck(e == 0 and d_one >= 1 and Fraction(401 ** 2) >= threshold,
       "C10 S_401 in A3_ann")


# =================================================================== D =====
def block_D():
    word = C_WORD * 3 + W_WORD
    counts_s = vertex_count(word, L400)
    counts_c = vertex_count(C_WORD, L400)
    p, h = len(C_WORD), len(word)
    numerators = {u: abs(p * counts_s.get(u, 0) - counts_c[u] * h)
                  for u in counts_c}
    ck_eq(len(numerators), 401, "D1 401 vertex patterns")
    ck_eq(sorted(set(numerators.values())), [0, 401], "D2 numerators 0/401")
    ck_eq(sum(1 for v in numerators.values() if v == 0), 1, "D3 one zero")
    ck_eq(sum(1 for v in numerators.values() if v == 401), 400, "D4 400 at 401")

    variance = var_vertex()
    threshold = 560 * variance * L400 / CPRIME
    need = ceil_sqrt_fraction(threshold)
    ck_eq(need, 4164745301, "D5 exact needed numerator")
    ck((need - 1) ** 2 * CPRIME < 560 * variance * L400, "D6 lower side")
    ck(560 * variance * L400 <= need ** 2 * CPRIME, "D7 upper side")
    ck(max(numerators.values()) < need, "D8 vertex arm below the boundary")

    ck(vertex_balanced(C_WORD, C_WORD, L400), "D9a positive control, same word")
    ck(vertex_balanced(C_WORD * 2, C_WORD, L400),
       "D9b positive control, proportional")
    ck(not vertex_balanced(C_WORD + W_WORD, C_WORD, L400),
       "D9 S_401 not (L-1)-balanced")
    ck(not vertex_balanced(C_WORD * 3 + W_WORD, C_WORD, L400),
       "D10 still not at m = 3")
    separating = [u for u in set(counts_s) | set(counts_c)
                  if counts_s.get(u, 0) > 0 and counts_c.get(u, 0) == 0]
    ck_eq(len(separating), 400, "D11 400 separating vertices")
    ck(all(counts_s[u] == 1 for u in separating),
       "D12 each separating vertex has count one in S")
    # r0 = 3: degree 1 and degree 2 are balanced (checking one translate of
    # each offset set suffices), degree 3 is not (the CCC triple separates).
    witness = C_WORD + W_WORD
    h, p = len(witness), len(C_WORD)
    letters_s = window_counter(witness, 1)
    letters_c = window_counter(C_WORD, 1)
    ck(all(p * letters_s.get((a,), 0) == h * letters_c.get((a,), 0)
           for a in "ACGT"), "D13 degree 1 balanced")
    ck(all(p * pair_counter(witness, lag).get(key, 0) ==
           h * pair_counter(C_WORD, lag).get(key, 0)
           for lag in range(1, L400)
           for key in set(pair_counter(witness, lag)) |
           set(pair_counter(C_WORD, lag))),
       "D14 degree 2 balanced")
    triple_e = pattern_count(C_WORD, OFFSETS, LETTERS)
    triple_d = pattern_count(witness, OFFSETS, LETTERS)
    ck_eq(triple_e, 0, "D15 triple annihilates")
    ck(triple_d * 401 != triple_e * 802, "D16 triple separates")
    ck(not pattern_count(witness, (0, 1, 3), LETTERS) * 401 ==
       pattern_count(C_WORD, (0, 1, 3), LETTERS) * h,
       "D17 r0 = 3: degree 3 fails, degrees 1 and 2 hold")


# =================================================================== E =====
def de_bruijn_cycles(order):
    """Simple cycles of B(2,order) as vertex tuples, one per rotation."""
    seen = set()
    cycles = []
    for length in range(1, 2 ** order + 1):
        for word in itertools.product((0, 1), repeat=length):
            # keep one representative per necklace of the word
            if min(rot for rot in rotations(word)) != word:
                continue
            vertices = tuple(tuple(word[(i + j) % length] for j in range(order))
                             for i in range(length))
            if len(set(vertices)) != length:
                continue
            anchor = vertices.index(min(vertices))
            canonical = vertices[anchor:] + vertices[:anchor]
            if canonical in seen:
                continue
            seen.add(canonical)
            cycles.append(canonical)
    return cycles


def rotate_cycle(vertices, target):
    for i in range(len(vertices)):
        if vertices[i] == target:
            return vertices[i:] + vertices[:i]
    return None


def two_petal_word(m, m2, xv, yv):
    shared = set(xv) & set(yv)
    if not shared:
        return None
    anchor = min(shared)
    xs = rotate_cycle(xv, anchor)
    ys = rotate_cycle(yv, anchor)
    sequence = xs * m + ys * m2
    word = tuple(v[0] for v in sequence)
    # the walk must be an Euler circuit of m*1_X + m2*1_Y: its vertex
    # multiset is exactly the one prescribed by the sequence
    if window_counter(word, len(xv[0])) != Counter(sequence):
        return None
    return word, sequence


def block_E():
    # S_401 itself
    c_windows = window_counter(C_WORD, L400)
    y_windows = window_counter(C_WORD + W_WORD, L400) - c_windows
    c_vx = {w[:-1] for w in c_windows} | {w[1:] for w in c_windows}
    y_vx = {w[:-1] for w in y_windows} | {w[1:] for w in y_windows}
    ck(not (y_vx <= c_vx), "E1 V(Y) not contained in V(C) on S_401")
    counts_s = vertex_count(C_WORD + W_WORD, L400)
    counts_c = vertex_count(C_WORD, L400)
    extra = y_vx - c_vx
    ck(all(counts_s.get(u, 0) > 0 and counts_c.get(u, 0) == 0 for u in extra),
       "E2 every Y-only vertex separates on S_401")
    ck_eq(len(extra), 400, "E3 400 Y-only vertices on S_401")

    # |Y| = 1: the extra case of Corollary 5.2, a genuine two-petal truth at
    # L = 2 with C = 01 and Y the self-loop 00 at the shared vertex 0.
    c2, y2, s2 = (0, 1), (0, 0), (0, 0, 1)
    ck_eq(window_counter(s2, 2),
          add_counters(window_counter(c2, 2), Counter({y2: 1})),
          "E8a two-petal form with |Y| = 1")
    ck(set(y2) <= set(c2), "E8b V(Y) contained in V(C)")
    ck(is_primitive(s2), "E8c S primitive")
    fibre = [w for w in itertools.product((0, 1), repeat=3)
             if window_counter(w, 2) == window_counter(s2, 2)]
    ck_eq(len({min(rotations(w)) for w in fibre}), 1, "E8d singleton fibre")
    ck(not vertex_balanced(s2, c2, 2), "E8e still separated at the vertex degree")
    ck(2 * vertex_count(s2, 2)[(0,)] != 3 * vertex_count(c2, 2)[(0,)],
       "E8f at the shared vertex m + m2 != h/p")

    expected_cycles = {3: 19, 4: 179}
    expected_checks = {4: 555, 5: 67467}
    for order in (3, 4):
        read_len = order + 1
        cycles = de_bruijn_cycles(order)
        ck_eq(len(cycles), expected_cycles[order],
              "E4 simple cycles of B(2,%d)" % order)
        vertex_sets = [set(c) for c in cycles]
        checked = 0
        balanced = 0
        separating_found = 0
        for i in range(len(cycles)):
            for j in range(len(cycles)):
                if i == j or not (vertex_sets[i] & vertex_sets[j]):
                    continue
                if vertex_sets[j] <= vertex_sets[i]:
                    continue
                for m, m2 in ((1, 1), (2, 1), (1, 2)):
                    built = two_petal_word(m, m2, cycles[i], cycles[j])
                    if built is None:
                        continue
                    word, sequence = built
                    ref = tuple(v[0] for v in cycles[i])
                    checked += 1
                    if vertex_balanced(word, ref, read_len):
                        balanced += 1
                    p, h = len(ref), len(word)
                    counts_w = vertex_count(word, read_len)
                    counts_r = vertex_count(ref, read_len)
                    if any(counts_w.get(u, 0) > 0 and counts_r.get(u, 0) == 0
                           for u in set(vertex_sets[j]) - set(vertex_sets[i])):
                        separating_found += 1
        ck_eq(checked, expected_checks[read_len],
              "E5 exact checked instances at L=%d" % read_len)
        ck_eq(balanced, 0, "E6 no balanced instance at L=%d" % read_len)
        ck_eq(separating_found, checked,
              "E7 the proof's separating vertex exists in every instance")


# =================================================================== F =====
def block_F():
    # r0 >= 4 is audited only for triple-balanced truths (R-TB1).  At L = 400
    # every TB truth is triple-balanced because the triple threshold is < 1.
    ck(560 * V3MAX * L400 < CPRIME, "F1 L = 400: TB is triple-balanced")
    ck(560 * V3MAX * 178115 > CPRIME,
       "F2 beyond L = 178115 triple balance is not forced")


# =================================================================== G =====
def block_G():
    # G1: a mutated C must break pair balance
    def pair_balanced(word, ref):
        h, p = len(word), len(ref)
        for t in range(L400):
            left, right = pair_counter(word, t), pair_counter(ref, t)
            for key in set(left) | set(right):
                if p * left.get(key, 0) != h * right.get(key, 0):
                    return False
        return True

    bad = C_WORD[:397] + "A" + C_WORD[398:]
    ck(bad != C_WORD, "G1a mutation changes the word")
    ck(pair_balanced(C_WORD + W_WORD, C_WORD), "G1b true C is balanced")
    ck(not pair_balanced(bad + W_WORD, bad), "G1c mutated C breaks pair balance")

    # G2: a mutated triple offset must break the certificate
    def certificate(offsets):
        e = pattern_count(C_WORD, offsets, LETTERS)
        d = pattern_count(C_WORD + W_WORD, offsets, LETTERS)
        return e == 0 and d == 1 and abs(401 * d - e * 802) == 401

    ck(certificate(OFFSETS), "G2a true offsets accepted")
    ck(not certificate((0, 1, 2)), "G2b mutated offsets rejected")

    # G3: a mutated vertex count must break the separation certificate
    u = min(({w[:-1] for w in window_counter(C_WORD + W_WORD, L400)}
             | {w[1:] for w in window_counter(C_WORD + W_WORD, L400)}) -
            ({w[:-1] for w in window_counter(C_WORD, L400)}
             | {w[1:] for w in window_counter(C_WORD, L400)}))
    counts_s = vertex_count(C_WORD + W_WORD, L400)
    counts_c = vertex_count(C_WORD, L400)
    ck(counts_s.get(u, 0) > 0 and counts_c.get(u, 0) == 0, "G3a true counts")
    mutated = dict(counts_s)
    mutated[u] = 0
    ck(not (mutated.get(u, 0) > 0 and counts_c.get(u, 0) == 0), "G3b mutated rejected")

    # G4: the V3max boundary is exact
    def boundary(length):
        return 560 * V3MAX * length <= CPRIME

    ck(boundary(178114), "G4a true boundary accepted")
    ck(not boundary(178115), "G4b next value rejected")

    # G5: a mutated threshold factor reverses the exact boundary inequality
    ck(560 * V3MAX * 178114 <= CPRIME, "G5a true factor")
    ck(561 * V3MAX * 178114 > CPRIME, "G5b mutated factor rejected")

    # G6: the witness h is exactly (m+1)p
    ck_eq(H_WIT, (M_LAPS + 1) * 401, "G6 h identity")
    ck(H_WIT != (M_LAPS + 2) * 401, "G7 mutated h rejected")


# ==================================================================== main ==
def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    ck_eq(CHECKS + 1, PINNED, "pinned total")
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
