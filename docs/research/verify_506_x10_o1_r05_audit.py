#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-r05-506.md (#506, milestone 2, leaf O1, E10).

Written from scratch for the independent audit; it shares no code with the
packet verifier verify_506_x10_o1_r05.py.  Standard library only; every
decision is an exact integer comparison; no floating point is used.  The
check total is pinned in TOTAL and asserted at the end, and every block
failure is fatal.

Independent representation: a length-9 word is the integer bit vector
``sum_j w[j] 2^j`` (position j is bit j), so the prefix is ``e & 255`` and the
suffix is ``e >> 1``.  Marginals are computed by tensor contraction (summing
out the coordinates outside A) rather than by pattern matching.  Support
connectivity is checked with union-find rather than a BFS.

The script checks the finite difference-level certificate of the note and
no analytical proof: the C/E data, the circulation, every marginal, the short
separating marginal and the derived c_S window multiset.  It also runs two
mutation blocks: one over the certificate predicates (statement-level
mutations included), and one over temporary copies of the packet verifier
source, each of which must be rejected by the named packet assertion.
"""

import shutil
import subprocess
import sys
import tempfile
from itertools import combinations, product
from math import gcd
from pathlib import Path

L = 9
N = 1 << L
VERT = 1 << (L - 1)

C_BITS = (
    "011101110010010111000000001001001100110000010100000111001111111101011000011111"
    "011111100010101010001101101110101001101111011010001011001110100100000011000111"
    "101000010000110100111000110010100101011111001101010110110010001110110001000100"
    "1111000010111100101101"
)

E = (
    84590792931, -64474149902, -7601738427, 11524967056, -7601738427, 5861749680, -7601738427, 5779271304,
    0, -7601738427, -38829906479, 37089917732, -31778812262, 29718264787, -86085118495, 84262651372,
    -7601738427, 0, -7601738427, 0, -7601738427, 0, 55598862574, -43852067857,
    -48577621546, 44683162711, -7601738427, 10354748264, -7601738427, 16560353784, 125895710693, -129907130504,
    14031774622, -21633513049, -10847861651, 3246123224, -69061646705, 64938911438, 191398794970, -199000533397,
    -7601738427, 18577165208, -7601738427, 0, -59685661279, 63650934748, 44276336483, -31940021774,
    10627568800, -7601738427, -160258930541, 169352793106, -62867186011, 71783662656, -7601738427, 4074524168,
    103961479562, -111563217989, 90913134864, -81954519507, 96768004023, -102899847218, -166450591856, 160969276813,
    -52225599295, 41766649612, 0, -7601738427, -7601738427, 19401688016, 30848324905, -35203940108,
    1356058056, -7601738427, 58014722086, -48707628073, -7601738427, 14786961464, 72118230688, -79001187659,
    -7601738427, 11951628248, -62082789211, 73058215992, 4084315512, -10610535187, 0, -7601738427,
    103364774020, -94442296359, -7601738427, 0, -7601738427, 0, -117469344626, 129805659335,
    -110131906816, 111047525997, 17502299512, -7601738427, 186365373714, -198018489885, -252063392479, 269967216868,
    66946580742, -62818482833, -7601738427, 4788378736, 0, -7601738427, 4074524168, -7601738427,
    71288221301, -64443211768, 227913384056, -248591813235, -38693015918, 40029822571, -7601738427, 12450458160,
    -222426907096, 214153955405, -76713622074, 85042293559, 20479059488, -7601738427, 120662878256, -133200699867,
    11524967056, -7601738427, 0, -7601738427, -43394794605, 35793056178, -57891770579, 57109199456,
    0, -7601738427, 28033092681, -16233143092, 164238503460, -156024830863, -7601738427, 0,
    -36512346591, 30266666220, 14785887336, -7601738427, 11951628248, -7601738427, 4957204192, -7601738427,
    15392088320, -7601738427, 0, -7601738427, -97027451303, 95624419540, -8455269788, 14278539977,
    -11748174179, 6819167304, 11951628248, -7601738427, 14785887336, -7601738427, -112534382163, 124442704416,
    -58299359521, 54781936606, -7601738427, 8310221048, 0, -7601738427, 68537879120, -69387880491,
    -7601738427, 6589053872, 102261647677, -103682415696, 106478482806, -105537650689, -9014126355, 1412387928,
    -62185954173, 73962421154, 0, -7601738427, -7601738427, 3336191240, -27428313515, 29360817016,
    38034780242, -50881808237, 13762647176, -7601738427, -12880864275, 11332009080, 18038470152, -7601738427,
    -129058077600, 143127363893, -7601738427, 0, -7601738427, 0, -7601738427, 13786845720,
    18528614064, -7601738427, 0, -7601738427, 14307198848, -7601738427, 4788378736, -7601738427,
    8785047197, -16386785624, 24325038546, -21476647317, 43712445366, -47239659625, -19538463171, 13349112672,
    -7601738427, 15797206984, 8758129008, -7601738427, -27085374745, 37453473638, 156280589755, -184652839830,
    160181640616, -161702107875, -50336058446, 45591593931, -91095656931, 93911487000, -54193271244, 59041990977,
    -7601738427, 0, -148542564756, 155906036969, -61184788924, 50377517785, -7601738427, 17880572600,
    68161989850, -71966160589, 10204029384, -7601738427, -7601738427, 11380940424, 59258290141, -53816235160,
    -64474149902, 68397378531, 5861749680, -13347434179, 0, -7601738427, 5541190952, -7601738427,
    -7601738427, 0, 31228168052, -25343123015, 27884353427, -26965254950, 95043733852, -88274071183,
    0, -7601738427, 3479003160, -7601738427, 18577165208, -7601738427, -51633589105, 56188382566,
    51603451919, -35589300146, 16518215072, -13881962523, 0, -7601738427, -132027553888, 124425815461,
    -24490724305, 14031774622, 22647811240, -7601738427, 62815966334, -55631817425, -184213571933, 192117576426,
    11951628248, -7601738427, 1075518752, -7601738427, 68608138940, -71252673175, -51878074910, 44276336483,
    -9711949619, 17502299512, 148605814370, -151448968717, 66995283920, -74597022347, 0, -7601738427,
    -97116470029, 90884788810, -89576328211, 86803239240, -105040955714, 111228518703, 179327912917, -173507098424,
    56148827924, -49368388039, -7601738427, 6819167304, 0, -7601738427, -22634652308, 27602201681,
    -7601738427, 14785887336, -53664832265, 46063093838, 15392088320, -22388699891, -73521262451, 84824457848,
    2672731552, -7601738427, 69266938120, -61149893739, -7601738427, 11319017808, -7601738427, 6751737056,
    -104377458575, 93021528340, 8542570544, -7601738427, 19378205408, -7601738427, 113203797439, -127873155834,
    97284878821, -104886617248, -19051154707, 18038470152, -172296087421, 190416751458, 244461654052, -263782109575,
    -56019705105, 55216744406, 14307198848, -7601738427, -7601738427, 10450129656, -7601738427, 1412387928,
    -63092752744, 65599602349, -217545285163, 220219563160, 37172548659, -44774287086, 10417568496, -7601738427,
    214825168669, -206790483192, 65906350935, -74763459386, -24283230227, 10204029384, -116883676259, 138642754848,
    -7601738427, 116053928, -7601738427, 5541190952, 35793056178, -29908011141, 58810869056, -50339536787,
    -7601738427, 3479003160, -17057665900, 20787936553, -148224351687, 158661083412, 0, -7601738427,
    26053396908, -15220593407, -7601738427, 15505742920, -7601738427, 1075518752, -7601738427, 0,
    -7601738427, 4758584080, -7601738427, 0, 90795770084, -98397508511, 14642832777, -8457725484,
    18528614064, -7601738427, -19553366675, 12569287800, -7601738427, 0, 105537770592, -113139509019,
    53370352646, -46664892225, 11319017808, -9160222419, -11355930235, 8542570544, -56761412139, 54718522096,
    0, -7601738427, -84140983640, 84361960173, -107281443505, 112243111110, 11862517584, -7601738427,
    64692803778, -71288143157, -7601738427, 10417568496, 15636423904, -12193299691, 13349112672, -7601738427,
    -45520464741, 48821260762, -7877602139, 16073070696, 8758129008, -7601738427, -7601738427, 0,
    139890881101, -135223359400, 1075518752, -7601738427, 4758584080, -7601738427, 0, -7601738427,
    -7601738427, 617659552, -7601738427, 0, -7601738427, 9760533816, -7601738427, 5558848384,
    -16386785624, 16607762157, -19363370941, 25737426474, -50307784745, 50055489694, 22981587384, -7601738427,
    10902534448, -7601738427, -7601738427, 0, 31752896446, -43979693313, -159123744102, 177051101403,
    -167165719491, 154100369448, 52494853835, -47634483974, 91316633464, -87537431467, 53940976193, -43662142020,
    10902534448, -7601738427, 136315767889, -137978679668, 48119438881, -45517147924, 11380940424, -7601738427,
    -64861193829, 70303248810, -7601738427, 11380940424, 13043793408, -7601738427, -53816235160, 23880871989,
)

M = 263782109575
H = 67528220051200
SHORT_A = (0, 1, 2, 3, 4)
SHORT_PHI = (0, 0, 0, 0, 0)
SHORT_E = 7252674016
SHORT_C = 8
TOTAL = 8307

CHECKS = 0


def check(cond, label):
    global CHECKS
    if not cond:
        raise AssertionError("FAILED: " + label)
    CHECKS += 1


def must_fail(pred, label):
    """The mutated predicate must be false (or rejected by an inner assertion)."""
    global CHECKS
    try:
        rejected = not pred()
    except AssertionError:
        rejected = True
    if not rejected:
        raise AssertionError("MUTATION SURVIVED: " + label)
    CHECKS += 1


# ------------------------------------------------------------ own encoding
def pack(bits):
    value = 0
    for j, b in enumerate(bits):
        value |= b << j
    return value


def unpack(value):
    return tuple((value >> j) & 1 for j in range(L))


WORDS = tuple(product((0, 1), repeat=L))
WORD_VAL = tuple(pack(w) for w in WORDS)
EV = [0] * N
for _idx, _val in enumerate(WORD_VAL):
    EV[_val] = E[_idx]
C_VAL = tuple(pack(tuple(int(C_BITS[(i + j) % len(C_BITS)]) for j in range(L))) for i in range(len(C_BITS)))
C_SET = set(C_VAL)
C_IND = [0] * N
for _e in C_VAL:
    C_IND[_e] += 1
CV = [EV[e] + M * C_IND[e] for e in range(N)]


def contract(X, keep):
    """Marginal table of X over the coordinates in keep, by summing out the rest."""
    keep = tuple(sorted(keep))
    table = {unpack(v): X[v] for v in range(N)}
    for j in range(L - 1, -1, -1):
        if j in keep:
            continue
        reduced = {}
        for bits, value in table.items():
            key = bits[:j] + bits[j + 1:]
            reduced[key] = reduced.get(key, 0) + value
        table = reduced
    return table


def marginal(X, A, phi):
    return contract(X, A)[tuple(phi)]


def circulation(X):
    out = [0] * VERT
    inn = [0] * VERT
    for e, x in enumerate(X):
        out[e & (VERT - 1)] += x
        inn[e >> 1] += x
    return out == inn


def connected(X):
    parent = list(range(VERT))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    degree = [0] * VERT
    for e, x in enumerate(X):
        if x <= 0:
            continue
        u, v = e & (VERT - 1), e >> 1
        degree[u] += x
        degree[v] += x
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    roots = {find(v) for v in range(VERT) if degree[v] > 0}
    return len(roots) == 1


# ------------------------------------------------------------------ blocks
def block_A():
    check(len(C_BITS) == 256, "[A] C length")
    check(set(C_BITS) <= {"0", "1"}, "[A] C binary")
    check(len(E) == N, "[A] E length")
    check(all(type(x) is int for x in E), "[A] E integral")
    check(sorted(WORD_VAL) == list(range(N)), "[A] word encoding is a bijection")
    verts = [v & (VERT - 1) for v in C_VAL]
    check(len(verts) == 256, "[A] 256 C vertices")
    check(len(set(verts)) == 256, "[A] C vertices distinct")
    check(set(verts) == set(range(VERT)), "[A] C is Hamiltonian")
    check(len(C_SET) == 256, "[A] C windows distinct")
    check(
        all(C_VAL[i] & (VERT - 1) == verts[i] and C_VAL[i] >> 1 == verts[(i + 1) % 256] for i in range(256)),
        "[A] C windows are the consecutive edges",
    )
    g = 0
    for x in E:
        g = gcd(g, abs(x))
    check(g == 1, "[A] gcd E")
    check(min(E) == -263782109575, "[A] min E")
    check(max(E) == 269967216868, "[A] max E")
    check(sum(E) == 0, "[A] sum E")
    check(sum(1 for x in E if x < 0) == 256, "[A] E negative count")
    check(sum(1 for x in E if x == 0) == 35, "[A] E zero count")
    check(sum(1 for x in E if x > 0) == 221, "[A] E positive count")


def block_B():
    out = [0] * VERT
    inn = [0] * VERT
    for e, x in enumerate(EV):
        out[e & (VERT - 1)] += x
        inn[e >> 1] += x
    for v in range(VERT):
        check(out[v] == inn[v], f"[B] circulation at {v}")


def block_C():
    for k in range(1, 5):
        for A in combinations(range(L), k):
            table = contract(EV, A)
            for key in sorted(table):
                check(table[key] == 0, f"[C] E marginal k={k} A={A} phi={key}")


def block_D():
    count = 0
    for A in combinations(range(L), 5):
        if max(A) - min(A) != L - 1:
            continue
        count += 1
        table = contract(EV, A)
        for key in sorted(table):
            check(table[key] == 0, f"[D] E full-span 5 A={A} phi={key}")
    check(count == 35, "[D] 35 full-span 5-sets")


def block_E():
    check(max(SHORT_A) - min(SHORT_A) == 4, "[E] short span")
    check(max(SHORT_A) - min(SHORT_A) < L - 1, "[E] short is not full span")
    check(marginal(EV, SHORT_A, SHORT_PHI) == SHORT_E, "[E] E short marginal")
    check(marginal(C_IND, SHORT_A, SHORT_PHI) == SHORT_C, "[E] C short marginal")
    check(marginal(CV, SHORT_A, SHORT_PHI) == M * SHORT_C + SHORT_E, "[E] c_S short marginal")
    check(M * SHORT_C + SHORT_E == 2117509550616, "[E] short sum value")
    check(M * SHORT_C == 2110256876600, "[E] short C value")


def block_F():
    check({e for e in range(N) if EV[e] < 0} == C_SET, "[F] negative support is C")
    check(all(EV[e] >= 0 for e in range(N) if e not in C_SET), "[F] E nonnegative off C")
    check(max(-EV[e] for e in C_SET) == M, "[F] M is the C maximum of -E")
    check(all(x >= 0 for x in CV), "[F] c_S nonnegative")
    check(sum(CV) == H, "[F] c_S total")
    check(H == 256 * M, "[F] H is 256 M")
    check(sum(1 for x in CV if x > 0) == 476, "[F] c_S positive edges")
    check(sum(1 for e in C_SET if CV[e] == 0) == 1, "[F] one zero C edge")
    check(circulation(CV), "[F] c_S circulation")
    check(connected(CV), "[F] c_S support connected")
    ends = set()
    for e, x in enumerate(CV):
        if x > 0:
            ends.add(e & (VERT - 1))
            ends.add(e >> 1)
    check(ends == set(range(VERT)), "[F] c_S support meets every vertex")


def block_G():
    # Balance of c_S against C at every degree <= 4 and at every full-span 5-set.
    for k in range(1, 5):
        for A in combinations(range(L), k):
            ts = contract(CV, A)
            tc = contract(C_IND, A)
            for key in sorted(ts):
                check(ts[key] == M * tc[key], f"[G] balance k={k} A={A} phi={key}")
    for A in combinations(range(L), 5):
        if max(A) - min(A) != L - 1:
            continue
        ts = contract(CV, A)
        tc = contract(C_IND, A)
        for key in sorted(ts):
            check(ts[key] == M * tc[key], f"[G] full-span balance A={A} phi={key}")
    check(
        marginal(CV, SHORT_A, SHORT_PHI) != M * marginal(C_IND, SHORT_A, SHORT_PHI),
        "[G] the short 5-set separates",
    )
    check(
        not any(
            marginal(EV, A, phi) != 0
            for A in combinations(range(L), 4)
            for phi in product((0, 1), repeat=4)
        ),
        "[G] no 4-set separates",
    )
    separating = {
        max(A) - min(A)
        for A in combinations(range(L), 5)
        for phi in product((0, 1), repeat=5)
        if marginal(EV, A, phi) != 0
    }
    check(bool(separating) and max(separating) <= L - 2, "[G] every separating 5-set has span <= L-2")
    check(
        not any(
            marginal(EV, A, phi) != 0
            for A in combinations(range(L), 5)
            if max(A) - min(A) == L - 1
            for phi in product((0, 1), repeat=5)
        ),
        "[G] no full-span 5-set separates",
    )
    r0 = next(
        r
        for r in range(1, L + 1)
        if any(
            marginal(EV, A, phi) != 0
            for A in combinations(range(L), r)
            for phi in product((0, 1), repeat=r)
        )
    )
    check(r0 == 5, "[G] minimal separating degree is 5")
    check(len(list(combinations(range(L), 5))) == 126, "[G] 126 five-sets")
    check(sum(1 for A in combinations(range(L), 5) if max(A) - min(A) == L - 1) == 35, "[G] 35 full-span five-sets")
    check(len(list(combinations(range(L - 2), 3))) == 35, "[G] C(7,3) = 35")
    check(sum(1 for k in range(1, 5) for A in combinations(range(L), k) for _ in product((0, 1), repeat=k)) == 2850, "[G] 2850 lower marginals")
    check(sum(1 for A in combinations(range(L), 5) if max(A) - min(A) == L - 1 for _ in product((0, 1), repeat=5)) == 1120, "[G] 1120 full-span marginals")


def block_H():
    negC = set(C_VAL)

    def support(X):
        return {e for e in range(N) if X[e] < 0}

    bad = list(EV)
    bad[C_VAL[0]] = 0
    must_fail(lambda: support(bad) == negC, "[H] changed C weight keeps the negative support")
    bad = list(EV)
    bad[next(e for e in range(N) if (e & (VERT - 1)) != (e >> 1))] += 1
    must_fail(lambda: circulation(bad), "[H] one moved E entry is a circulation")
    bad = list(EV)
    bad[0], bad[1] = bad[1], bad[0]
    must_fail(lambda: circulation(bad), "[H] swapped E entries are a circulation")
    must_fail(lambda: all(x >= 0 for x in EV), "[H] E is nonnegative")
    must_fail(lambda: support(EV) < negC, "[H] negative support is a strict subset of C")
    alt = (negC - {C_VAL[0]}) | {next(e for e in range(N) if e not in negC)}
    must_fail(lambda: support(EV) == alt, "[H] a different 256-set is the negative support")
    must_fail(lambda: sum(1 for x in E if x > 0) == 220, "[H] E positive count")
    must_fail(lambda: H == 255 * M, "[H] H is 255 M")
    must_fail(lambda: marginal(C_IND, SHORT_A, SHORT_PHI) == SHORT_C + 1, "[H] C short marginal pin")
    must_fail(lambda: marginal(EV, SHORT_A, SHORT_PHI) == SHORT_E + 1, "[H] E short marginal pin")
    must_fail(
        lambda: any(
            marginal(EV, A, phi) != 0
            for A in combinations(range(L), 4)
            for phi in product((0, 1), repeat=4)
        ),
        "[H] some 4-set separates",
    )
    must_fail(
        lambda: any(
            marginal(EV, A, phi) != 0
            for A in combinations(range(L), 5)
            if max(A) - min(A) == L - 1
            for phi in product((0, 1), repeat=5)
        ),
        "[H] some full-span 5-set separates",
    )
    must_fail(lambda: marginal(EV, SHORT_A, SHORT_PHI) == 0, "[H] the short 5-set vanishes")
    must_fail(
        lambda: all(
            marginal(CV, A, phi) == M * marginal(C_IND, A, phi)
            for A in combinations(range(L), 5)
            if max(A) - min(A) == L - 1
            for phi in product((0, 1), repeat=5)
        )
        and marginal(CV, SHORT_A, SHORT_PHI) == M * marginal(C_IND, SHORT_A, SHORT_PHI),
        "[H] every 5-set is balanced",
    )
    low = [EV[e] + (M - 1 if e in negC else 0) for e in range(N)]
    must_fail(
        lambda: all(x >= 0 for x in low) and sum(1 for e in negC if low[e] == 0) == 1,
        "[H] M-1 keeps nonnegativity and one zero edge",
    )
    must_fail(lambda: sum(CV) == 2 * H, "[H] c_S total is 2 H")


PACKET = Path(__file__).resolve().parent / "verify_506_x10_o1_r05.py"

PACKET_MUTATIONS = (
    ("check(min(E) == -263782109575", "check(min(E) == -263782109574", "[A] min E"),
    ("check(max(E) == 269967216868", "check(max(E) == 269967216869", "[A] max E"),
    ("check(sum(E) == 0", "check(sum(E) == 1", "[A] sum E"),
    ('check(g == 1, "[A] gcd of E is 1")', 'check(g == 2, "[A] gcd of E is 1")', "[A] gcd of E is 1"),
    ("check(sum(1 for x in E if x < 0) == 256", "check(sum(1 for x in E if x < 0) == 255", "[A] E negative count"),
    ("check(sum(1 for x in E if x == 0) == 35", "check(sum(1 for x in E if x == 0) == 34", "[A] E zero count"),
    ("check(len(set(C_VERTICES)) == 256", "check(len(set(C_VERTICES)) == 255", "[A] C vertices are distinct"),
    ("check(count == 35", "check(count == 34", "[D] 35 full-span 5-sets"),
    ("SHORT_E = 7252674016", "SHORT_E = 7252674017", "[E] pinned E short marginal"),
    ("SHORT_C = 8", "SHORT_C = 9", "[E] pinned C short marginal"),
    ('check(marginal(C_IND, SHORT_A, SHORT_PHI) == SHORT_C', 'check(marginal(C_IND, SHORT_A, SHORT_PHI) != SHORT_C', "[E] pinned C short marginal"),
    ("check(sum(1 for y in Y if y > 0) == 476", "check(sum(1 for y in Y if y > 0) == 477", "[F] c_S positive edge count"),
    ("check(sum(1 for i in C_SET if Y[i] == 0) == 1", "check(sum(1 for i in C_SET if Y[i] == 0) == 2", "[F] one zero C edge"),
    ("check(H == M * 256", "check(H == M * 255", "[F] H equals M times 256"),
    ("E_circ[nonloop] += 1", "E_circ[nonloop] += 0", "MUTATION SURVIVED"),
    ("TOTAL = 4272", "TOTAL = 4273", "check total"),
)


def run_packet(path):
    return subprocess.run(
        [sys.executable, str(path)],
        capture_output=True,
        text=True,
        timeout=180,
        cwd=str(path.parent),
    )


def block_I():
    source = PACKET.read_text(encoding="utf-8")
    tmp = Path(tempfile.mkdtemp(prefix="r05audit-"))
    try:
        base = tmp / "base.py"
        base.write_text(source, encoding="utf-8")
        result = run_packet(base)
        check(result.returncode == 0 and "4272 checks passed" in result.stdout, "[I] unmutated packet verifier runs")
        for index, (old, new, token) in enumerate(PACKET_MUTATIONS):
            check(source.count(old) == 1, f"[I] mutation {index} target is unique")
            mutated = tmp / f"m{index}.py"
            mutated.write_text(source.replace(old, new), encoding="utf-8")
            result = run_packet(mutated)
            check(result.returncode != 0, f"[I] mutation {index} ({token}) is rejected")
            check(token in result.stderr + result.stdout, f"[I] mutation {index} fails at {token}")
    finally:
        shutil.rmtree(tmp)


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    if CHECKS != TOTAL:
        raise AssertionError(f"check total {CHECKS} != pinned {TOTAL}")
    print(f"{CHECKS} checks passed (pinned total {TOTAL})")
    print("OK")


if __name__ == "__main__":
    main()
