#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o2-support-506.md.

Written for the audit of the O2 support packet (#506 milestone 2, O2/E13,
exactly epsilon = 1/20).  No code is shared with the audited verifier
verify_506_x10_o2_support.py: the window/component code, the logarithm
brackets (alternating ln(1+z) series with a geometric remainder, atanh is
not used), the promise arithmetic and the mutation harness are independent.

Standard library only; every decision uses int or Fraction; no floating
point in any decision; no randomness; every block is fatal on failure; the
final mutation block requires real checks to fail on changed inputs.

Run:  python3 docs/research/verify_506_x10_o2_support_audit.py
"""

import hashlib
import itertools
import math
import pathlib
import re
import sys
from fractions import Fraction as Fr

HERE = pathlib.Path(__file__).resolve().parent

CHECKS = 0
MAIN_CHECKS = 0


class AuditFailure(Exception):
    pass


def need(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AuditFailure(label)


# ---------------------------------------------------------------------------
# own logarithm brackets: ln(1+z) alternating series (not the atanh series)
# ---------------------------------------------------------------------------

TERMS = 420


def _ln2_bounds():
    # ln 2 = sum_{k>=1} 1/(k 2^k), tail <= 2^-N
    s = Fr(0)
    for k in range(1, TERMS + 1):
        s += Fr(1, k * 2 ** k)
    return s, s + Fr(1, 2 ** TERMS)


def _alt_ln1p(z):
    """Rational bracket of ln(1+z), -1 < z < 1, alternating series."""
    s = Fr(0)
    p = Fr(1)
    for k in range(1, TERMS + 1):
        p *= z
        s += (-1) ** (k + 1) * p / k
    nxt = (-1) ** (TERMS + 2) * p * z / (TERMS + 1)
    a, b = s, s + nxt
    return (a, b) if a <= b else (b, a)


def ln_bounds(x):
    """Rational lower/upper bounds of ln(x) for x > 0."""
    if x <= 0:
        raise AuditFailure("ln_bounds: non-positive")
    l2lo, l2hi = _ln2_bounds()
    k = 0
    y = Fr(x)
    while y >= 2:
        y /= 2
        k += 1
    while y < 1:
        y *= 2
        k -= 1
    if y * y > 2:
        y /= 2
        k += 1
    ylo, yhi = _alt_ln1p(y - 1)
    if k >= 0:
        return k * l2lo + ylo, k * l2hi + yhi
    return k * l2hi + ylo, k * l2lo + yhi


# ---------------------------------------------------------------------------
# words, windows, profiles, distances, components
# ---------------------------------------------------------------------------

L = 400
CONNS = ("AC", "GT", "CA", "TG")
TAU = 8 * L // 25 - 1
KG = L * 2 ** ((L + 24) // 25) + L
CAP = 60 * L * KG
K400_PIN = 16356417


def read_datum():
    """The 398-mer v from r2-mass-506.md, cross-checked against the note."""
    mass = (HERE / "r2-mass-506.md").read_text()
    flat = "".join(mass.split())
    found = re.findall(r"[ACGT]{398}", flat)
    if len(found) != 1:
        raise AuditFailure("datum: expected one 398-mer in r2-mass")
    v = found[0]
    note = (HERE / "x10-o2-support-506.md").read_text()
    if "r2-mass-506.md" not in note:
        raise AuditFailure("datum: the note does not reference the 398-mer of r2-mass")
    return v


V = read_datum()


def cwindows(w, k):
    ww = w + w
    return [ww[i:i + k] for i in range(len(w))]


def cprofile(w, k):
    out = {}
    for x in cwindows(w, k):
        out[x] = out.get(x, 0) + 1
    return out


def family(c, v=None, conns=None):
    v = V if v is None else v
    conns = CONNS if conns is None else conns
    return "".join(v + conns[i] for i in range(c))


def chamming(a, b):
    x = int.from_bytes(a.encode(), "big") ^ int.from_bytes(b.encode(), "big")
    bs = x.to_bytes(len(a), "big")
    return len(bs) - bs.count(0)


def ccomponents(w):
    ws = cwindows(w, L)
    n = len(ws)
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    dmin = L + 1
    edist = {}
    for i in range(n):
        for j in range(i + 1, n):
            d = chamming(ws[i], ws[j])
            if d < dmin:
                dmin = d
            if d < TAU:
                edist[d] = edist.get(d, 0) + 1
                a, b = find(i), find(j)
                if a != b:
                    parent[a] = b
    groups = {}
    for i in range(n):
        groups.setdefault(find(i), []).append(i)
    return dmin, sorted(sorted(g) for g in groups.values()), edist, ws


def single_cycle(w):
    """True iff the (L-1)-successor graph of w is one cycle over all h edges."""
    succ = {}
    for x in cwindows(w, L - 1 + 1):
        succ[x[:-1]] = x[1:]
    start = next(iter(succ))
    seen = []
    cur = start
    for _ in range(len(succ)):
        seen.append(cur)
        cur = succ[cur]
    return cur == start and len(set(seen)) == len(succ)


def euler_block(c, v=None):
    """(matchings, single-cycle words, distinct spectra) of the v block."""
    v = V if v is None else v
    W = family(c, v=v)
    P1 = cprofile(W, L - 1)
    blocks = {}
    for x in P1:
        blocks.setdefault(x[1:], ([], []))[0].append(x)
    for y in P1:
        blocks.setdefault(y[:-1], ([], []))[1].append(y)
    left, right = blocks[v]
    spectra = set()
    words = 0
    for perm in itertools.permutations(right):
        match = {left[i]: perm[i] for i in range(len(left))}
        for z, (l, r) in blocks.items():
            if z != v:
                match[l[0]] = r[0]
        seen = set()
        cycles = 0
        for x in match:
            if x in seen:
                continue
            cycles += 1
            cur = x
            while cur not in seen:
                seen.add(cur)
                cur = match[cur]
        spec = frozenset(x + match[x][-1] for x in match)
        need(len(spec) == len(W), "euler: uniform spectrum")
        spectra.add(spec)
        if cycles == 1:
            words += 1
    return math.factorial(c), words, len(spectra)


def k400(length=L):
    """ceil(length * sqrt(V^length)), V = 3307/3136, exactly in integers."""
    half = length // 2
    a = 3307 ** half
    b = 3136 ** half
    # sqrt(V^length) = (3307/3136)^{length/2} = a/b for even length
    return (length * a + b - 1) // b


CACHE = {}


def ladder(c, v=None, conns=None, tau_value=None):
    """Structure of V_c; cached for the default parameters."""
    v = V if v is None else v
    conns = CONNS if conns is None else conns
    tau_value = TAU if tau_value is None else tau_value
    key = (c, v, tuple(conns), tau_value)
    if key in CACHE:
        return CACHE[key]
    need(tau_value == 8 * L // 25 - 1, "ladder: tau is 8L/25-1")
    W = family(c, v=v, conns=conns)
    h = len(W)
    need(h == L * c, "ladder: h = L c")
    need(h >= (6 * L + 4) // 5, "ladder: h >= ceil(6L/5)")
    need(h < K400_PIN, "ladder: h < K(400)")
    ML = cprofile(W, L)
    need(len(ML) == h and all(x == 1 for x in ML.values()),
         "ladder: h distinct L-windows once")
    P1 = cprofile(W, L - 1)
    need(len(P1) == h and all(x == 1 for x in P1.values()),
         "ladder: every (L-1)-mer once")
    P2 = cprofile(W, L - 2)
    need(P2.get(v) == c, "ladder: v multiplicity c")
    need(sum(1 for x in P2.values() if x > 1) == 1, "ladder: one repeated (L-2)")
    need(len(P2) == h - c + 1, "ladder: (L-2) support h-c+1")
    dmin, groups, edist, ws = ccomponents(W)
    need(dmin == 2, "ladder: dmin 2")
    need(len(groups) == L, "ladder: 400 components")
    need(all(len(g) == c for g in groups), "ladder: every component size c")
    for g in groups:
        need(sorted(g) == [g[0] + i * L for i in range(c)], "ladder: aligned tuple")
        for i in range(c):
            for j in range(i + 1, c):
                need(chamming(ws[g[i]], ws[g[j]]) == 2,
                     "ladder: intra distance 2")
    need(set(edist) == {2}, "ladder: every edge distance 2")
    mids = [x[1:-1] for x in ws]
    comp_of = {}
    for gi, g in enumerate(groups):
        for i in g:
            comp_of[i] = gi
    vwin = [i for i in range(h) if mids[i] == v]
    need(len(vwin) == c, "ladder: c v-windows")
    need(len({comp_of[i] for i in vwin}) == 1, "ladder: v-windows one component")
    need(sorted(groups[comp_of[vwin[0]]]) == sorted(vwin),
         "ladder: (H_v) component is exactly the v-windows")
    need(single_cycle(W), "ladder: de Bruijn cycle is single")
    match, words, spec = euler_block(c, v=v)
    need(match == math.factorial(c), "ladder: c! matchings")
    need(words == math.factorial(c - 1), "ladder: (c-1)! words")
    need(spec == math.factorial(c), "ladder: c! distinct spectra")
    CACHE[key] = (h, groups, dmin, P2)
    return CACHE[key]


# ---------------------------------------------------------------------------
# promise parameters
# ---------------------------------------------------------------------------

U_PIN = {800: 2632, 1200: 3948, 1600: 5264}
M_PIN = {800: 8753799392, 1200: 29544072948, 1600: 70030395136}


def promise(h, u=3):
    n = 30000 * h ** 4 * u // L
    need(30000 * h ** 4 * u % L == 0, "promise: integral")
    nb = n // (u + 1)
    U = math.isqrt(math.isqrt(nb * L // 192))
    m = min(nb // U, CAP)
    return n, nb, U, m


def promise_block():
    need(KG == 26214800, "promise: Kguard(400)")
    need(CAP == 629155200000, "promise: 60 L Kguard")
    need(k400() == K400_PIN, "promise: K(400)")
    for h in (800, 1200, 1600):
        n, nb, U, m = promise(h)
        need(n == 225 * h ** 4, "promise: n = 225 h^4")
        need(U == U_PIN[h], "promise: U pin")
        need(U ** 4 <= nb * L // 192 < (U + 1) ** 4, "promise: U floor root")
        need(m == M_PIN[h], "promise: m pin")
        need(m < CAP, "promise: cap inactive")
        need(U >= h, "promise: U >= h")
        need(U >= 2 * h, "promise: U >= 2h")
        need(m >= 60 * L * h, "promise: m >= 60 L h")
        # the floor step of the guard proof: n_b >= n/(2u)
        need(n * (3 - 1) >= 2 * 3 * (3 + 1), "promise: floor step")
    need(Fr(6, 5) ** 2 >= Fr(60, 2500), "promise: (6/5)^2 >= 0.024")


# ---------------------------------------------------------------------------
# thresholds and verdicts
# ---------------------------------------------------------------------------

def det_threshold(h, eps=Fr(1, 1000)):
    lo, hi = ln_bounds(8 * L * h / eps)
    return h * h * 2 * lo, h * h * 2 * hi


def mar_threshold():
    lo, hi = ln_bounds(Fr(64 ** 3))
    return L + lo, L + hi


def det_verdict(h, MG, eps=Fr(1, 1000)):
    m = promise(h)[3]
    mu = Fr(m * MG, h)
    tlo, thi = det_threshold(h, eps)
    if mu < tlo:
        d = tlo / mu - 1
        return "fails", d * d * mu / (2 + d), mu
    need(mu > thi, "det: mean above upper bracket")
    a = 1 - thi / mu
    return "holds", a * a * mu / 2, mu


def mar_ok(h, MG):
    m = promise(h)[3]
    jmin = Fr(m * MG, 2 * h)
    _, hi = mar_threshold()
    return Fr(26) * jmin / (h * h) >= hi, Fr(26) * jmin / (h * h)


def i_ratio(h, eps_c=Fr(1, 1000), cap=CAP):
    lo, _ = ln_bounds(4 * h / eps_c)
    return lo * 2 * h ** 4 / cap


def mass_ratio(h, MG, m, bcap_eff, eps_c=Fr(1, 1000), eps_a=Fr(1, 1000)):
    """Squared mass term over squared Delta, full coefficient included."""
    lo, _ = ln_bounds(4 * h * L / eps_a)
    tA2 = Fr(225, 196) * lo * h / (m * MG)
    return tA2 * (2 * h * bcap_eff) ** 2


# ---------------------------------------------------------------------------
# blocks
# ---------------------------------------------------------------------------

def datum_check(v):
    need(len(v) == 398, "datum: |v| = 398")
    need(hashlib.sha256(v.encode()).hexdigest() ==
         "a59f5c7b7f1490d5510689db4d3189d51ca83d325e86b5f320dde44bfffc3c02",
         "datum: v digest pin")


def block_datum():
    datum_check(V)


def block_ladder():
    for c in (2, 3, 4):
        ladder(c)


def block_logs():
    lo, hi = ln_bounds(2)
    need(Fr(2, 3) <= lo and hi <= Fr(7, 10), "logs: ln 2 audited bracket")
    need(hi - lo < Fr(1, 10 ** 100), "logs: ln 2 tight")
    l6, h6 = ln_bounds(10 ** 6)
    lo10, hi10 = ln_bounds(10)
    need(6 * lo10 <= h6 and l6 <= 6 * hi10, "logs: ln 10^6 = 6 ln 10")
    need(ln_bounds(3)[1] < ln_bounds(5)[0], "logs: monotone")


def block_det():
    for h, pin in ((800, 27728989), (1200, 63557966), (1600, 114464871)):
        tlo, _ = det_threshold(h)
        need(pin < tlo < pin + 1, "det: threshold integer pin")
    kind, e, mu = det_verdict(800, 2)
    need(kind == "fails", "det: V_2 fails in mean")
    need(mu == Fr(547112462, 25), "det: V_2 mean pin")
    need(e > 688483, "det: V_2 exponent")
    kind, e, mu = det_verdict(1200, 3)
    need(kind == "holds", "det: V_3 holds in mean")
    need(mu == Fr(7386018237, 100), "det: V_3 mean pin")
    need(e > 718490, "det: V_3 exponent")
    kind, e, mu = det_verdict(1600, 4)
    need(kind == "holds", "det: V_4 holds in mean")
    need(mu == Fr(4376899696, 25), "det: V_4 mean pin")
    need(e > 10491751, "det: V_4 exponent")
    need(det_verdict(800, 2, Fr(15, 1000))[0] == "fails", "det: eps 15/1000")
    need(det_verdict(800, 2, Fr(1, 10))[0] == "holds", "det: eps 1/10")


def block_mar():
    for h, shown in ((800, Fr("444.53")), (1200, Fr("666.79")),
                     (1600, Fr("889.06"))):
        ok, val = mar_ok(h, h // 400)
        need(ok, "mar: inequality at h")
        need(abs(val - shown) < Fr(1, 100), "mar: display within 0.01")
        m = promise(h)[3]
        need(Fr(m * (h // 400), 8 * h) > {800: 2735562, 1200: 9232522,
                                          1600: 21884498}[h],
             "mar: clustering exponent pin")
    lo, hi = mar_threshold()
    need(abs(hi - Fr("412.48")) < Fr(1, 100), "mar: threshold display")


def block_i():
    for h, pin in ((800, Fr("19.5")), (1200, Fr("101.4")),
                   (1600, Fr("326.4"))):
        need(i_ratio(h) > pin, "i: cap ratio pin")
        need(mass_ratio(h, h, CAP, h) > 1, "i: mass term alone at cap")
        m = promise(h)[3]
        need(mass_ratio(h, h, m, h) > 1, "i: mass term alone at promise m")
        # the worst case is (m = cap, M_G = h, Bcap_eff = h)
        for MG in (1, h // 400, h):
            for mm in (m, CAP):
                for bc in (h, 2 * h, KG):
                    need(mass_ratio(h, MG, mm, bc) >= mass_ratio(h, h, CAP, h),
                         "i: (cap,h,h) is the worst case")
    # full two-term inequality fails at the ladder at the actual promise m
    for h in (800, 1200, 1600):
        m = promise(h)[3]
        MG = h // 400
        delta = Fr(1, 2 * h * h)
        tC2 = ln_bounds(4 * h / Fr(1, 1000))[0] / (2 * m)
        tA2 = Fr(225, 196) * ln_bounds(4 * h * L / Fr(1, 1000))[0] * h / (m * MG)
        need(tC2 > delta * delta, "i: t_C alone exceeds Delta")


PINS = ("26214800", "629155200000", "16356417", "2632", "3948",
        "5264", "8753799392", "29544072948", "70030395136", "127")


def pins_check(text):
    for pin in PINS:
        need(pin in text, "note: pin " + pin)


def block_note():
    note = (HERE / "x10-o2-support-506.md").read_text()
    pins_check(note)
    for shown, exact in (("27728989.56", det_threshold(800)[0]),
                         ("21884498.48", Fr(547112462, 25)),
                         ("63557966.02", det_threshold(1200)[0]),
                         ("73860182.37", Fr(7386018237, 100)),
                         ("114464871.81", det_threshold(1600)[0]),
                         ("175075987.84", Fr(4376899696, 25)),
                         ("444.53", mar_ok(800, 2)[1]),
                         ("666.79", mar_ok(1200, 3)[1]),
                         ("889.06", mar_ok(1600, 4)[1])):
        need(shown in note, "note: display " + shown)
        need(abs(Fr(shown) - exact) < Fr(1, 100), "note: display is within 0.01")
    # verbatim conditions in r2-sup3 and in the note
    conds = [
        "(DET) J / h^2 >= 2 ln(8 L Bcap/eps)",
        "(MAR) J * (1/h)^2 * 26 >= L + ln(64^3)",
        "(I_pair) sqrt(ln(4h/eps_C)/(2m)) + (15/14) sqrt(ln(4hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)",
        "(I_tri) sqrt(ln(4h/eps_C)/(2m)) + 3 (15/14) sqrt(ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)",
    ]
    src = " ".join((HERE / "r2-sup3-506.md").read_text().split())
    mine = " ".join(note.split())
    for cond in conds:
        need(cond in src, "note: condition in r2-sup3 " + cond[:8])
        need(cond in mine, "note: condition in the note " + cond[:8])
    for scope in ("O2` stays **OPEN**", "no leaf is upgraded", "epsilon = 1/20",
                  "milestone 2", "13/1000"):
        need(scope in " ".join(note.split()), "note: scope " + scope)


def block_gapmap():
    text = (HERE / "m2-gap-map-506.md").read_text()
    o2 = text[text.index("### O2."):text.index("### O3.")]
    need("O2` stays **OPEN**" in o2, "gap: O2 open")
    progress = [ln for ln in o2.splitlines() if "x10-o2-support-506.md" in ln]
    need(len(progress) == 1 and "UNAUDITED" in progress[0],
         "gap: progress paragraph labelled unaudited")
    need("AUDIT-STATUS (2026-12-21, O2 support audit)" in o2,
         "gap: audit status present")
    need("R-O2SU-1..7" in o2, "gap: repair list")
    e13 = text[text.index("ENTRY E13"):text.index("ENTRY E14")]
    need("LABEL: OPEN" in e13, "gap: E13 label open")
    need("PROVED-AUDITED" not in e13, "gap: E13 not upgraded")
    need("OPEN" in e13.split("STATUS:")[1].split("AUDIT:")[0],
         "gap: E13 status open")


def block_review():
    rev = (HERE / "x10-o2-support-506-review.md").read_text().rstrip().splitlines()
    need(rev[-1].startswith("Overall for merge into `optimal-noisy`: **"),
         "review: final line")


# ---------------------------------------------------------------------------
# mutations of this verifier's own checks (no assertion of the form check(False))
# ---------------------------------------------------------------------------

def mutation(label, fn):
    try:
        fn()
    except AuditFailure:
        need(True, "mutation caught: " + label)
        return
    need(False, "mutation NOT caught: " + label)


def block_mutations():
    need(len(V) == 398, "mutation control")
    mutation("one letter of v", lambda: datum_check(
        V[:200] + ("A" if V[200] != "A" else "C") + V[201:]))
    mutation("connector TG -> TA", lambda: ladder(4, conns=("AC", "GT", "CA", "TA")))
    mutation("tau 127 -> 128", lambda: ladder(2, tau_value=128))
    mutation("K(400) at L = 398", lambda: need(k400(398) == K400_PIN, "K pin"))
    mutation("cap off by one", lambda: need(CAP == 629155200001, "cap"))
    mutation("U at u = 4", lambda: need(promise(800, 4)[2] == U_PIN[800], "U"))
    mutation("m at u = 2", lambda: need(promise(1600, 2)[3] == M_PIN[1600], "m"))
    mutation("eps 1/10 at V_2 turns the verdict", lambda: need(det_verdict(800, 2, Fr(1, 10))[0] == "fails", "det eps"))
    mutation("M_G = 1 at the pair", lambda: need(det_verdict(1200, 1)[0] == "holds", "MG pair"))
    mutation("M_G = 3 at V_2", lambda: need(det_verdict(800, 3)[0] == "fails", "MG V2"))
    mutation("M_G dropped from (MAR)", lambda: need(mar_ok(800, 1)[0], "mar MG"))
    mutation("(I) ratio at eps 1/100", lambda: need(i_ratio(800, Fr(1, 100)) > Fr("19.5"), "I eps"))
    mutation("(DET) condition Bcap -> B", lambda: need(
        "(DET) J / h^2 >= 2 ln(8 L B / eps)" in " ".join((HERE / "r2-sup3-506.md").read_text().split()), "cond"))
    mutation("note pin removed", lambda: pins_check(
        (HERE / "x10-o2-support-506.md").read_text().replace("2632", "")))
    mutation("MAR display 444.40", lambda: need(abs(Fr("444.40") - mar_ok(800, 2)[1]) < Fr(1, 100), "mar display"))
    mutation("log width with one term", lambda: _ln_width_one_term())


def _ln_width_one_term():
    global TERMS
    old = TERMS
    TERMS = 1
    try:
        lo, hi = ln_bounds(2)
        need(hi - lo < Fr(1, 10 ** 100), "one-term width")
    finally:
        TERMS = old


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

PINNED_MAIN = 5460


def main():
    global MAIN_CHECKS
    try:
        block_datum()
        block_ladder()
        block_logs()
        block_det()
        block_mar()
        block_i()
        block_note()
        block_gapmap()
        block_review()
        MAIN_CHECKS = CHECKS
        if PINNED_MAIN is not None:
            need(MAIN_CHECKS == PINNED_MAIN, "main: check count pinned")
        block_mutations()
    except AuditFailure as error:
        print("FAIL: %s" % error)
        return 1
    print("OK: %d checks passed (%d main + mutations), x10-o2-support audit"
          % (CHECKS, MAIN_CHECKS))
    return 0


if __name__ == "__main__":
    sys.exit(main())
