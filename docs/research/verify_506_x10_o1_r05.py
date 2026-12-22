#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o1-r05-506.md (#506, milestone 2, leaf O1, E10).

Standard library only.  Every decision is made with integers; no floating
point is used in any decision.  The check total is pinned in ``TOTAL`` and
asserted at the end.  A failing check raises immediately (block failures are
fatal).  The final block reruns semantic mutations: each mutated datum or
statement must be rejected by the named predicate.

The script checks the finite certificate of the note and no analytical
proof.  Its exhaustive statements are complete only for the stated bounds.
"""

from collections import deque
from itertools import combinations, product
from math import gcd


TOTAL = 4272
CHECKS = 0


def check(cond, label):
    global CHECKS
    if not cond:
        raise AssertionError("FAILED: " + label)
    CHECKS += 1


def must_fail(pred, label):
    """The mutated predicate must be False; the rejection is one check."""
    global CHECKS
    if pred():
        raise AssertionError("MUTATION SURVIVED: " + label)
    CHECKS += 1


# ---------------------------------------------------------------- exact data
L = 9
C_BITS = (
'01110111001001011100000000100100110011000001010000011100111111110101100001111101'
    '11111000101010100011011011101010011011110110100010110011101001000000110001111010'
    '00010000110100111000110010100101011111001101010110110010001110110001000100111100'
    '0010111100101101'
)
E = (
84590792931, -64474149902, -7601738427, 11524967056, -7601738427, 5861749680,
    -7601738427, 5779271304, 0, -7601738427, -38829906479, 37089917732,
    -31778812262, 29718264787, -86085118495, 84262651372, -7601738427, 0,
    -7601738427, 0, -7601738427, 0, 55598862574, -43852067857,
    -48577621546, 44683162711, -7601738427, 10354748264, -7601738427, 16560353784,
    125895710693, -129907130504, 14031774622, -21633513049, -10847861651, 3246123224,
    -69061646705, 64938911438, 191398794970, -199000533397, -7601738427, 18577165208,
    -7601738427, 0, -59685661279, 63650934748, 44276336483, -31940021774,
    10627568800, -7601738427, -160258930541, 169352793106, -62867186011, 71783662656,
    -7601738427, 4074524168, 103961479562, -111563217989, 90913134864, -81954519507,
    96768004023, -102899847218, -166450591856, 160969276813, -52225599295, 41766649612,
    0, -7601738427, -7601738427, 19401688016, 30848324905, -35203940108,
    1356058056, -7601738427, 58014722086, -48707628073, -7601738427, 14786961464,
    72118230688, -79001187659, -7601738427, 11951628248, -62082789211, 73058215992,
    4084315512, -10610535187, 0, -7601738427, 103364774020, -94442296359,
    -7601738427, 0, -7601738427, 0, -117469344626, 129805659335,
    -110131906816, 111047525997, 17502299512, -7601738427, 186365373714, -198018489885,
    -252063392479, 269967216868, 66946580742, -62818482833, -7601738427, 4788378736,
    0, -7601738427, 4074524168, -7601738427, 71288221301, -64443211768,
    227913384056, -248591813235, -38693015918, 40029822571, -7601738427, 12450458160,
    -222426907096, 214153955405, -76713622074, 85042293559, 20479059488, -7601738427,
    120662878256, -133200699867, 11524967056, -7601738427, 0, -7601738427,
    -43394794605, 35793056178, -57891770579, 57109199456, 0, -7601738427,
    28033092681, -16233143092, 164238503460, -156024830863, -7601738427, 0,
    -36512346591, 30266666220, 14785887336, -7601738427, 11951628248, -7601738427,
    4957204192, -7601738427, 15392088320, -7601738427, 0, -7601738427,
    -97027451303, 95624419540, -8455269788, 14278539977, -11748174179, 6819167304,
    11951628248, -7601738427, 14785887336, -7601738427, -112534382163, 124442704416,
    -58299359521, 54781936606, -7601738427, 8310221048, 0, -7601738427,
    68537879120, -69387880491, -7601738427, 6589053872, 102261647677, -103682415696,
    106478482806, -105537650689, -9014126355, 1412387928, -62185954173, 73962421154,
    0, -7601738427, -7601738427, 3336191240, -27428313515, 29360817016,
    38034780242, -50881808237, 13762647176, -7601738427, -12880864275, 11332009080,
    18038470152, -7601738427, -129058077600, 143127363893, -7601738427, 0,
    -7601738427, 0, -7601738427, 13786845720, 18528614064, -7601738427,
    0, -7601738427, 14307198848, -7601738427, 4788378736, -7601738427,
    8785047197, -16386785624, 24325038546, -21476647317, 43712445366, -47239659625,
    -19538463171, 13349112672, -7601738427, 15797206984, 8758129008, -7601738427,
    -27085374745, 37453473638, 156280589755, -184652839830, 160181640616, -161702107875,
    -50336058446, 45591593931, -91095656931, 93911487000, -54193271244, 59041990977,
    -7601738427, 0, -148542564756, 155906036969, -61184788924, 50377517785,
    -7601738427, 17880572600, 68161989850, -71966160589, 10204029384, -7601738427,
    -7601738427, 11380940424, 59258290141, -53816235160, -64474149902, 68397378531,
    5861749680, -13347434179, 0, -7601738427, 5541190952, -7601738427,
    -7601738427, 0, 31228168052, -25343123015, 27884353427, -26965254950,
    95043733852, -88274071183, 0, -7601738427, 3479003160, -7601738427,
    18577165208, -7601738427, -51633589105, 56188382566, 51603451919, -35589300146,
    16518215072, -13881962523, 0, -7601738427, -132027553888, 124425815461,
    -24490724305, 14031774622, 22647811240, -7601738427, 62815966334, -55631817425,
    -184213571933, 192117576426, 11951628248, -7601738427, 1075518752, -7601738427,
    68608138940, -71252673175, -51878074910, 44276336483, -9711949619, 17502299512,
    148605814370, -151448968717, 66995283920, -74597022347, 0, -7601738427,
    -97116470029, 90884788810, -89576328211, 86803239240, -105040955714, 111228518703,
    179327912917, -173507098424, 56148827924, -49368388039, -7601738427, 6819167304,
    0, -7601738427, -22634652308, 27602201681, -7601738427, 14785887336,
    -53664832265, 46063093838, 15392088320, -22388699891, -73521262451, 84824457848,
    2672731552, -7601738427, 69266938120, -61149893739, -7601738427, 11319017808,
    -7601738427, 6751737056, -104377458575, 93021528340, 8542570544, -7601738427,
    19378205408, -7601738427, 113203797439, -127873155834, 97284878821, -104886617248,
    -19051154707, 18038470152, -172296087421, 190416751458, 244461654052, -263782109575,
    -56019705105, 55216744406, 14307198848, -7601738427, -7601738427, 10450129656,
    -7601738427, 1412387928, -63092752744, 65599602349, -217545285163, 220219563160,
    37172548659, -44774287086, 10417568496, -7601738427, 214825168669, -206790483192,
    65906350935, -74763459386, -24283230227, 10204029384, -116883676259, 138642754848,
    -7601738427, 116053928, -7601738427, 5541190952, 35793056178, -29908011141,
    58810869056, -50339536787, -7601738427, 3479003160, -17057665900, 20787936553,
    -148224351687, 158661083412, 0, -7601738427, 26053396908, -15220593407,
    -7601738427, 15505742920, -7601738427, 1075518752, -7601738427, 0,
    -7601738427, 4758584080, -7601738427, 0, 90795770084, -98397508511,
    14642832777, -8457725484, 18528614064, -7601738427, -19553366675, 12569287800,
    -7601738427, 0, 105537770592, -113139509019, 53370352646, -46664892225,
    11319017808, -9160222419, -11355930235, 8542570544, -56761412139, 54718522096,
    0, -7601738427, -84140983640, 84361960173, -107281443505, 112243111110,
    11862517584, -7601738427, 64692803778, -71288143157, -7601738427, 10417568496,
    15636423904, -12193299691, 13349112672, -7601738427, -45520464741, 48821260762,
    -7877602139, 16073070696, 8758129008, -7601738427, -7601738427, 0,
    139890881101, -135223359400, 1075518752, -7601738427, 4758584080, -7601738427,
    0, -7601738427, -7601738427, 617659552, -7601738427, 0,
    -7601738427, 9760533816, -7601738427, 5558848384, -16386785624, 16607762157,
    -19363370941, 25737426474, -50307784745, 50055489694, 22981587384, -7601738427,
    10902534448, -7601738427, -7601738427, 0, 31752896446, -43979693313,
    -159123744102, 177051101403, -167165719491, 154100369448, 52494853835, -47634483974,
    91316633464, -87537431467, 53940976193, -43662142020, 10902534448, -7601738427,
    136315767889, -137978679668, 48119438881, -45517147924, 11380940424, -7601738427,
    -64861193829, 70303248810, -7601738427, 11380940424, 13043793408, -7601738427,
    -53816235160, 23880871989,
)
M = 263782109575
H = 67528220051200
SHORT_A = (0, 1, 2, 3, 4)
SHORT_PHI = (0, 0, 0, 0, 0)
SHORT_E = 7252674016
SHORT_C = 8

WORDS = tuple(product((0, 1), repeat=L))
IDX = {w: i for i, w in enumerate(WORDS)}
N = len(WORDS)
C_VERTICES = tuple(
    tuple(int(C_BITS[(i + j) % len(C_BITS)]) for j in range(L - 1))
    for i in range(len(C_BITS))
)
C_WORDS = tuple(
    tuple(int(C_BITS[(i + j) % len(C_BITS)]) for j in range(L))
    for i in range(len(C_BITS))
)
C_SET = {IDX[w] for w in C_WORDS}
C_IND = [0] * N
for w in C_WORDS:
    C_IND[IDX[w]] += 1
ALL_VERTICES = set(product((0, 1), repeat=L - 1))


def marginal(X, A, phi):
    return sum(
        X[i]
        for i, w in enumerate(WORDS)
        if all(w[a] == ph for a, ph in zip(A, phi))
    )


def circulation_ok(X):
    for v in ALL_VERTICES:
        out = sum(X[IDX[w]] for w in WORDS if w[: L - 1] == v)
        inn = sum(X[IDX[w]] for w in WORDS if w[1:] == v)
        if out != inn:
            return False
    return True


def marginals_zero(X, orders):
    for k in orders:
        for A in combinations(range(L), k):
            for phi in product((0, 1), repeat=k):
                if marginal(X, A, phi) != 0:
                    return False
    return True


def full_span5_zero(X):
    for A in combinations(range(L), 5):
        if max(A) - min(A) != L - 1:
            continue
        for phi in product((0, 1), repeat=5):
            if marginal(X, A, phi) != 0:
                return False
    return True


def sign_support_ok(X, cycle_set):
    return {i for i, x in enumerate(X) if x < 0} == cycle_set and all(
        X[i] >= 0 for i in range(N) if i not in cycle_set
    )


def cycle_ok(bits):
    if len(bits) != len(C_BITS):
        return False
    vertices = [
        tuple(int(bits[(i + j) % len(bits)]) for j in range(L - 1))
        for i in range(len(bits))
    ]
    return len(set(vertices)) == len(bits) and set(vertices) == ALL_VERTICES


def totals_ok(m, h):
    return m == M and h == H and h == m * len(C_SET)


def cS_ok(X, cycle_ind, m):
    Y = [X[i] + m * cycle_ind[i] for i in range(N)]
    if any(y < 0 for y in Y):
        return False
    if sum(Y) != m * sum(cycle_ind):
        return False
    if not circulation_ok(Y):
        return False
    adj = {v: set() for v in ALL_VERTICES}
    for i, w in enumerate(WORDS):
        if Y[i] > 0:
            u, v = w[:-1], w[1:]
            adj[u].add(v)
            adj[v].add(u)
    seen = {C_VERTICES[0]}
    queue = deque(seen)
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen == ALL_VERTICES


# ------------------------------------------------------------ [A] exact data
def block_A():
    check(len(C_BITS) == 256, "[A] C has length 256")
    check(set(C_BITS) <= {"0", "1"}, "[A] C bits are binary")
    check(len(E) == N == 512, "[A] E has one entry per 9-mer")
    check(all(type(x) is int for x in E), "[A] E entries are integers")
    check(len(C_VERTICES) == 256, "[A] 256 C vertices")
    check(len(set(C_VERTICES)) == 256, "[A] C vertices are distinct")
    check(set(C_VERTICES) == ALL_VERTICES, "[A] C is Hamiltonian")
    check(len(C_SET) == 256, "[A] C has 256 distinct window edges")
    check(all(C_IND[i] == 1 for i in C_SET), "[A] C window count is one on C")
    check(sum(C_IND) == 256, "[A] C has total 256")
    check(
        all(
            C_WORDS[i][: L - 1] == C_VERTICES[i]
            and C_WORDS[i][1:] == C_VERTICES[(i + 1) % 256]
            for i in range(256)
        ),
        "[A] C words are the consecutive C edges",
    )
    g = 0
    for x in E:
        g = gcd(g, abs(x))
    check(g == 1, "[A] gcd of E is 1")
    check(min(E) == -263782109575, "[A] min E")
    check(max(E) == 269967216868, "[A] max E")
    check(sum(E) == 0, "[A] sum E is zero")
    check(sum(1 for x in E if x < 0) == 256, "[A] E negative count")
    check(sum(1 for x in E if x == 0) == 35, "[A] E zero count")
    check(sum(1 for x in E if x > 0) == 221, "[A] E positive count")


# --------------------------------------------------------- [B] circulation
def block_B():
    for v in ALL_VERTICES:
        out = sum(E[IDX[w]] for w in WORDS if w[: L - 1] == v)
        inn = sum(E[IDX[w]] for w in WORDS if w[1:] == v)
        check(out == inn, f"[B] E circulation at {v}")


# ------------------------------------------------------- [C] lower marginals
def block_C():
    for k in range(1, 5):
        for A in combinations(range(L), k):
            for phi in product((0, 1), repeat=k):
                check(marginal(E, A, phi) == 0, f"[C] E marginal k={k} A={A} phi={phi}")


# ------------------------------------------------------- [D] full-span five
def block_D():
    count = 0
    for A in combinations(range(L), 5):
        if max(A) - min(A) != L - 1:
            continue
        count += 1
        for phi in product((0, 1), repeat=5):
            check(marginal(E, A, phi) == 0, f"[D] E full-span 5 A={A} phi={phi}")
    check(count == 35, "[D] 35 full-span 5-sets at L=9")


# ------------------------------------------------------- [E] short separation
def block_E():
    check(max(SHORT_A) - min(SHORT_A) == 4, "[E] short A has span 4")
    check(max(SHORT_A) - min(SHORT_A) < L - 1, "[E] short A is not full span")
    check(marginal(E, SHORT_A, SHORT_PHI) == SHORT_E, "[E] pinned E short marginal")
    check(marginal(C_IND, SHORT_A, SHORT_PHI) == SHORT_C, "[E] pinned C short marginal")
    check(
        marginal([E[i] + M * C_IND[i] for i in range(N)], SHORT_A, SHORT_PHI)
        == M * SHORT_C + SHORT_E,
        "[E] c_S short marginal differs from M times C",
    )


# ------------------------------------------------ [F] sign support and c_S
def block_F():
    check({i for i, x in enumerate(E) if x < 0} == C_SET, "[F] negative support is C")
    check(all(E[i] >= 0 for i in range(N) if i not in C_SET), "[F] E nonnegative off C")
    check(max(-E[i] for i in C_SET) == M, "[F] M is the C maximum of -E")
    Y = [E[i] + M * C_IND[i] for i in range(N)]
    check(all(y >= 0 for y in Y), "[F] c_S is nonnegative")
    check(sum(Y) == H, "[F] c_S total is H")
    check(H == M * 256, "[F] H equals M times 256")
    check(sum(1 for y in Y if y > 0) == 476, "[F] c_S positive edge count")
    check(sum(1 for i in C_SET if Y[i] == 0) == 1, "[F] one zero C edge in c_S")
    check(circulation_ok(Y), "[F] c_S is a circulation")
    adj = {v: set() for v in ALL_VERTICES}
    for i, w in enumerate(WORDS):
        if Y[i] > 0:
            u, v = w[:-1], w[1:]
            adj[u].add(v)
            adj[v].add(u)
    seen = {C_VERTICES[0]}
    queue = deque(seen)
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    check(seen == ALL_VERTICES, "[F] c_S support is connected")


# --------------------------------------------------------- [G] mutations
def block_G():
    E_circ = list(E)
    nonloop = next(i for i, w in enumerate(WORDS) if w[: L - 1] != w[1:])
    E_circ[nonloop] += 1
    must_fail(lambda: circulation_ok(E_circ), "[G] E entry moved breaks circulation")

    E_swap = list(E)
    E_swap[0], E_swap[1] = E_swap[1], E_swap[0]
    must_fail(lambda: circulation_ok(E_swap), "[G] E entries swapped break circulation")

    must_fail(lambda: sign_support_ok([0] * N, C_SET), "[G] zero E has empty negative support")

    E_offneg = list(E)
    off = next(i for i in range(N) if i not in C_SET and E[i] > 0)
    E_offneg[off] = -1
    must_fail(lambda: sign_support_ok(E_offneg, C_SET), "[G] negative off C rejected")

    C_bad = C_BITS[:1] + ("0" if C_BITS[1] == "1" else "1") + C_BITS[2:]
    must_fail(lambda: cycle_ok(C_bad), "[G] flipped C bit is not the Hamiltonian cycle")

    C_short = set(C_SET)
    zero_edge = next(i for i in C_SET if E[i] + M == 0)
    C_short.remove(zero_edge)
    C_short_ind = [1 if i in C_short else 0 for i in range(N)]
    must_fail(lambda: cS_ok(E, C_short_ind, M), "[G] removed zero C edge makes c_S negative")

    must_fail(lambda: cS_ok(E, C_IND, M - 1), "[G] M-1 makes c_S negative")

    must_fail(lambda: totals_ok(M, H + 1), "[G] wrong H rejected")
    must_fail(lambda: totals_ok(M + 1, H), "[G] wrong M rejected")

    full_A = (0, 1, 2, 3, 8)
    must_fail(
        lambda: marginal(E, full_A, (0, 0, 0, 0, 0)) != 0,
        "[G] a full-span 5-set does not separate",
    )

    E_bad = list(E)
    E_bad[IDX[(0,) * L]] += 1
    must_fail(lambda: full_span5_zero(E_bad), "[G] changed full-window entry breaks full-span zero")

    must_fail(
        lambda: marginal(E, SHORT_A, SHORT_PHI) == SHORT_E + 1,
        "[G] wrong short marginal pin rejected",
    )


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    if CHECKS != TOTAL:
        raise AssertionError(f"check total {CHECKS} != pinned {TOTAL}")
    print(f"{CHECKS} checks passed (pinned total {TOTAL})")
    print("OK")


if __name__ == "__main__":
    main()
