#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-kedge2-506.md.

#506 milestone 2, exactly eps = 1/20, O3 (E16): the K window of K-EDGE at
every d = q D0 via d-IND, and the exact boundary of the independence route.

This verifier was written from scratch for the audit; it shares no code with
the packet verifier verify_506_x10_o3_kedge2.py.  It uses two independent
exact engines:

  C  the definitional engine: the 2m-circle ordered-pair count
     n11(S,s) - n11(T,s) for S = w+v+z and T = w+w, implemented with Python
     integer bit masks and popcounts;
  F  the C2-DEFECT quadratic formula of the note, transcribed independently.

Blocks PA..PF reproduce every count pinned by the packet verifier using the
definitional engine only (the packet uses the formula engine for its scans).
Blocks WB..WX are wider scans on a different deterministic family, and block
WZ pins the exact boundary and witness values.  Every count is asserted
against a literal in PINS (DEEP_PINS with --deep); a missing pin is an error.
Every block failure raises AuditError, which no block catches and which
main() propagates.

--mutate           runs semantic mutations of this verifier's own checks;
                   every mutation must be detected.
--packet-mutations probes mutated copies of the packet verifier (the
                   committed file is never modified); each mutation is
                   recorded as caught or survived.
"""

import importlib.util
import os
import sys
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
PACKET = os.path.join(HERE, "verify_506_x10_o3_kedge2.py")


class AuditError(Exception):
    pass


# --------------------------------------------------------------------------
# pins
# --------------------------------------------------------------------------

PINS = {
    # packet counts reproduced with the definitional engine
    "PA": 876,
    "PB": 71800,
    "PD": 96932,
    "PC": 37700,
    "PC_instances": 93,
    "PC_nonzero_cut": 1038,
    "PE": 15456,
    "PF": 308,
    "PF_arr1": (0, 1, -2, 2),
    "PF_arr2": (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2),
    # wider scans on a different family
    "WB": 92800,
    "WD": 125512,
    "WC": 35328,
    "WC_instances": 103,
    "WC_nonzero_cut": 1134,
    "WE": 18740,
    "WX": 35840,
    "WK": 212684,
    "WL": 90832,
}

DEEP_PINS = dict(PINS)
DEEP_PINS.update({
    "PB": 299568,
    "PD": 604876,
    "PC": 159152,
    "PC_instances": 163,
    "PC_nonzero_cut": 3286,
})

ACTIVE = PINS


def need(name, value):
    table = ACTIVE
    if name not in table:
        raise AuditError("unpinned count %s = %r" % (name, value))
    want = table[name]
    if value != want:
        raise AuditError("%s: got %r, want %r" % (name, value, want))
    return value


def nonempty(name, value):
    if not value:
        raise AuditError("%s is vacuous (zero)" % name)
    return value


# --------------------------------------------------------------------------
# exact engines
# --------------------------------------------------------------------------

def periodic_bits(p, m):
    """Integer whose bit j is p[j mod q], j < m."""
    x = 0
    q = len(p)
    for j in range(m - 1, -1, -1):
        x = (x << 1) | p[j % q]
    return x


def rotate_bits(x, s, N):
    s %= N
    if s == 0:
        return x
    mask = (1 << N) - 1
    return ((x << s) | (x >> (N - s))) & mask


def pair_count(X, s, N):
    return (X & rotate_bits(X, s, N)).bit_count()


def defect_definitional(q, d, G, k, p, mut=None):
    """2m-circle ordered-pair defect, directly from the model words."""
    m = G + d
    N = 2 * m
    W = periodic_bits(p, m)
    P = W & ((1 << G) - 1)
    V = W >> G
    kk = k % G
    if mut == "zrot":
        kk = (kk - 1) % G
    Z = rotate_bits(P, (-kk) % G, G)
    VZ = V | (Z << d)
    S = W | (VZ << m)
    T = W | (W << m)
    if mut == "circle":
        S &= (1 << m) - 1
        T &= (1 << m) - 1
        N = m
    return [pair_count(S, s, N) - pair_count(T, s, N) for s in range(m)]


def word_list(p, m):
    q = len(p)
    return [p[j % q] for j in range(m)]


def defect_formula(q, d, G, k, p, mut=None):
    """The C2-DEFECT formula of the note, transcribed independently."""
    m = G + d
    w = word_list(p, m)
    P = w[:G]
    v = w[G:m]
    if mut == "zrot":
        z = [P[(x + k - 1) % G] for x in range(G)]
    else:
        z = [P[(x + k) % G] for x in range(G)]
    R = v + z
    b = [R[j] - w[j] for j in range(m)]
    if mut == "bsign":
        b = [b[j] if j < d else -b[j] for j in range(m)]
    out = []
    for s in range(m):
        lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
        if mut == "qwrap":
            Q = sum(b[j] * b[(j + s) % m] for j in range(m))
        else:
            Q = sum(b[j] * b[j + s] for j in range(m - s))
        out.append(lin + Q)
    return out


def cut(p, g):
    q = len(p)
    return sum((p[c] - p[(c + g) % q]) ** 2 for c in range(q))


def packet_family(qmax, D0max):
    """The family scanned by the packet verifier (as described in the note)."""
    out = []
    seen = set()
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in sorted({max(2, d - 1), d + 1, 6 * d + 2, 6 * d + 3}):
                ks = sorted({1, q, 2 * q, G // 2, G - 1, max(1, G - q)})
                for k in ks:
                    if 1 <= k < G and (q, d, G, k) not in seen:
                        seen.add((q, d, G, k))
                        out.append((q, d, G, k))
    return out


def audit_family(qmax, D0max):
    """A different deterministic family, used only by the audit blocks."""
    out = []
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for G in sorted({max(2, d - 2), d + 2, 5 * d + 1, 6 * d + 4}):
                for k in sorted({1, q - 1, q, q + 1, 2 * q, G - q, G - 2, G - 1}):
                    if 1 <= k < G:
                        out.append((q, d, G, k))
    return out


def each_word(q):
    return product((0, 1), repeat=q)


# --------------------------------------------------------------------------
# blocks reproducing the packet pins (definitional engine)
# --------------------------------------------------------------------------

def block_PA(mut=None):
    total = 0
    cases = [(2, 2, 11, 3), (3, 3, 17, 4), (2, 4, 14, 2), (3, 6, 23, 5),
             (4, 4, 21, 8)]
    for (q, d, G, k) in cases:
        m = G + d
        for p in each_word(q):
            ref = defect_definitional(q, d, G, k, p,
                                      mut=mut if mut == "circle" else None)
            got = defect_formula(q, d, G, k, p,
                                 mut=mut if mut in ("qwrap", "bsign", "zrot") else None)
            for s in range(1, m):
                if got[s] != ref[s]:
                    raise AuditError(
                        "PA at %r p=%r s=%d: formula %r != definition %r"
                        % ((q, d, G, k), p, s, got[s], ref[s]))
                total += 1
    return need("PA", total)


def block_PB(qmax, D0max, mut=None):
    total = 0
    for (q, d, G, k) in packet_family(qmax, D0max):
        K = G - k
        for p in each_word(q):
            A = defect_definitional(q, d, G, k, p)
            B = defect_definitional(q, q, G, k, p)
            for s in range(1, K + 1):
                ss = s + 1 if mut == "lag" else s
                if A[s] != B[ss]:
                    raise AuditError(
                        "PB at %r p=%r s=%d: %r != %r"
                        % ((q, d, G, k), p, s, A[s], B[ss]))
                total += 1
    return need("PB", total)


def block_PD(qmax, D0max, mut=None):
    total = 0
    for (q, d, G, k) in packet_family(qmax, D0max):
        K = G - k
        for dd in range(2 * q, d + 1, q):
            for p in each_word(q):
                A = defect_definitional(q, dd, G, k, p)
                if mut == "step":
                    B = defect_definitional(q, dd - q + 1, G, k, p)
                else:
                    B = defect_definitional(q, dd - q, G, k, p)
                for s in range(1, K + 1):
                    if A[s] != B[s]:
                        raise AuditError(
                            "PD at %r p=%r s=%d: %r != %r"
                            % ((q, dd, G, k), p, s, A[s], B[s]))
                    total += 1
    return need("PD", total)


def block_PC(qmax, D0max, mut=None):
    lags = instances = nonzero = 0
    for (q, d, G, k) in packet_family(qmax, D0max):
        if k % q and mut != "filter":
            continue
        rho = G % q
        instances += 1
        for p in each_word(q):
            Dq = defect_definitional(q, d, G, k, p)
            cr = cut(p, rho)
            if cr:
                nonzero += 1
            K = G - k
            rng = range(1, K) if mut == "prefix" else range(1, K + 1)
            for s in rng:
                if Dq[s] != 0:
                    raise AuditError(
                        "PC prefix at %r p=%r s=%d: %r"
                        % ((q, d, G, k), p, s, Dq[s]))
                lags += 1
            want = cr if mut == "sign" else -cr
            if Dq[K + q] != want:
                raise AuditError(
                    "PC edge at %r p=%r: %r != %r"
                    % ((q, d, G, k), p, Dq[K + q], want))
            lags += 1
    need("PC_instances", instances)
    need("PC_nonzero_cut", nonzero)
    return need("PC", lags)


def block_PE(mut=None):
    total = 0
    qmax, D0max = (4, 1) if mut == "family" else (4, 2)
    for (q, d, G, k) in packet_family(qmax, D0max):
        K = G - k
        m = G + d
        if K + 1 >= m:
            continue
        for p in each_word(q):
            A = defect_definitional(q, d, G, k, p)
            B = defect_definitional(q, d + q, G, k, p)
            start = K if mut == "start" else K + 1
            for s in range(start, m):
                if A[s] != B[s]:
                    raise AuditError(
                        "PE at %r p=%r s=%d: %r != %r"
                        % ((q, d, G, k), p, s, A[s], B[s]))
                total += 1
    return need("PE", total)


def block_PF(mut=None):
    lags = 0
    cases = [(2, 4, 8, 2), (3, 3, 17, 3), (3, 6, 6, 3), (2, 6, 3, 2),
             (3, 9, 10, 6), (2, 8, 25, 6)]
    for (q, d, G, k) in cases:
        if k % q:
            continue
        K = G - k
        rho = G % q
        for p in each_word(q):
            Dq = defect_definitional(q, d, G, k, p)
            for s in range(1, K + 1):
                if Dq[s] != 0:
                    raise AuditError("PF prefix at %r p=%r s=%d" % ((q, d, G, k), p, s))
                lags += 1
            if Dq[K + q] != -cut(p, rho):
                raise AuditError("PF edge at %r p=%r" % ((q, d, G, k), p))
            lags += 1
    arr1 = tuple(defect_definitional(2, 2, 2, 1, (0, 1)))
    arr2 = tuple(defect_definitional(2, 6, 13, 4, (0, 1)))[:12]
    need("PF_arr1", arr1)
    need("PF_arr2", arr2)
    return need("PF", lags)


# --------------------------------------------------------------------------
# wider independent scans
# --------------------------------------------------------------------------

def block_WB(mut=None):
    total = 0
    for (q, d, G, k) in audit_family(5, 3):
        K = G - k
        for p in each_word(q):
            A = defect_definitional(q, d, G, k, p)
            B = defect_definitional(q, q, G, k, p)
            for s in range(1, K + 1):
                if A[s] != B[s]:
                    raise AuditError("WB at %r p=%r s=%d" % ((q, d, G, k), p, s))
                total += 1
    return need("WB", total)


def block_WD(mut=None):
    total = 0
    for (q, d, G, k) in audit_family(5, 3):
        K = G - k
        for dd in range(2 * q, d + 1, q):
            for p in each_word(q):
                A = defect_definitional(q, dd, G, k, p)
                B = defect_definitional(q, dd - q, G, k, p)
                for s in range(1, K + 1):
                    if A[s] != B[s]:
                        raise AuditError("WD at %r p=%r s=%d" % ((q, dd, G, k), p, s))
                    total += 1
    return need("WD", total)


def block_WC(mut=None):
    lags = instances = nonzero = 0
    for (q, d, G, k) in audit_family(5, 3):
        if k % q:
            continue
        rho = G % q
        instances += 1
        for p in each_word(q):
            Dq = defect_definitional(q, d, G, k, p)
            cr = cut(p, rho)
            if cr:
                nonzero += 1
            K = G - k
            for s in range(1, K + 1):
                if Dq[s] != 0:
                    raise AuditError("WC at %r p=%r s=%d: %r" % ((q, d, G, k), p, s, Dq[s]))
                lags += 1
            if Dq[K + q] != -cr:
                raise AuditError("WC edge at %r p=%r: %r != %r" % ((q, d, G, k), p, Dq[K + q], -cr))
            lags += 1
    need("WC_instances", instances)
    need("WC_nonzero_cut", nonzero)
    return need("WC", lags)


def block_WE(mut=None):
    total = 0
    for (q, d, G, k) in audit_family(4, 2):
        K = G - k
        m = G + d
        if K + 1 >= m:
            continue
        for p in each_word(q):
            A = defect_definitional(q, d, G, k, p)
            B = defect_definitional(q, d + q, G, k, p)
            for s in range(K + 1, m):
                if A[s] != B[s]:
                    raise AuditError("WE at %r p=%r s=%d: %r != %r"
                                     % ((q, d, G, k), p, s, A[s], B[s]))
                total += 1
    return need("WE", total)


def block_WX(mut=None):
    """All-lag d-shift scan: finite evidence for Conjecture d-IND-ALL."""
    total = 0
    for (q, d, G, k) in audit_family(4, 2):
        m = G + d
        for p in each_word(q):
            A = defect_definitional(q, d, G, k, p)
            B = defect_definitional(q, d + q, G, k, p)
            for s in range(1, m):
                if A[s] != B[s]:
                    raise AuditError("WX at %r p=%r s=%d: %r != %r"
                                     % ((q, d, G, k), p, s, A[s], B[s]))
                total += 1
    return need("WX", total)


def block_WK(mut=None):
    """K-IND over every k, not only the packet family's six per instance."""
    total = 0
    for q in range(2, 5):
        for D0 in range(1, 4):
            d = q * D0
            for G in sorted({2, 3, 5, q, q + 1, d - 1, d, d + 1, 2 * d + 1,
                             6 * d + 2, 6 * d + 5}):
                if G < 2:
                    continue
                for k in range(1, G):
                    K = G - k
                    for p in each_word(q):
                        A = defect_definitional(q, d, G, k, p)
                        B = defect_definitional(q, q, G, k, p)
                        for s in range(1, K + 1):
                            if A[s] != B[s]:
                                raise AuditError("WK at %r p=%r s=%d" % ((q, d, G, k), p, s))
                            total += 1
    return need("WK", total)


def block_WL(mut=None):
    """The d-shift beyond K over every k of the packet's q, D0, G range."""
    total = 0
    for q in range(2, 5):
        for D0 in range(1, 3):
            d = q * D0
            for G in sorted({max(2, d - 1), d + 1, 6 * d + 2, 6 * d + 3}):
                m = G + d
                for k in range(1, G):
                    K = G - k
                    if K + 1 >= m:
                        continue
                    for p in each_word(q):
                        A = defect_definitional(q, d, G, k, p)
                        B = defect_definitional(q, d + q, G, k, p)
                        for s in range(K + 1, m):
                            if A[s] != B[s]:
                                raise AuditError("WL at %r p=%r s=%d" % ((q, d, G, k), p, s))
                            total += 1
    return need("WL", total)


def block_WZ(mut=None):
    """The exact boundary rows, the K+1 sharpness and the two-statement witness."""
    q, d, G, k = 2, 2, 2, 1
    K = G - k
    if K != 1:
        raise AuditError("WZ K")
    rows = {}
    G2 = G + q + (1 if mut == "witness" else 0)
    for s in (1, 2, 3):
        rows[s] = [(p, defect_definitional(q, d, G, k, p)[s],
                   defect_definitional(q, d, G2, k, p)[s]) for p in each_word(q)]
    want = {
        1: [((0, 0), 0, 0), ((0, 1), 1, 1), ((1, 0), 1, 1), ((1, 1), 0, 0)],
        2: [((0, 0), 0, 0), ((0, 1), -2, -2), ((1, 0), -2, -2), ((1, 1), 0, 0)],
        3: [((0, 0), 0, 0), ((0, 1), 2, 3), ((1, 0), 2, 3), ((1, 1), 0, 0)],
    }
    for s in (1, 2, 3):
        if rows[s] != want[s]:
            raise AuditError("WZ row %d: %r != %r" % (s, rows[s], want[s]))
    q, d, G, k, p = 3, 3, 20, 1, (0, 1, 1)
    K = G - k
    a = defect_definitional(q, d, G, k, p)
    b = defect_definitional(q, d, G + q, k, p)
    if (a[K], b[K]) != (7, 7) or (a[K + 1], b[K + 1]) != (-14, -13):
        raise AuditError("WZ 3319: %r %r" % ((a[K], b[K]), (a[K + 1], b[K + 1])))
    q, d, G, k, p, s = 2, 2, 15, 2, (0, 1), 14
    gs = (defect_definitional(q, d, G, k, p)[s], defect_definitional(q, d, G + q, k, p)[s])
    ds = (defect_definitional(q, d, G, k, p)[s], defect_definitional(q, d + q, G, k, p)[s])
    if gs != (1, 0) or ds != (1, 1):
        raise AuditError("WZ witness: G-shift %r d-shift %r" % (gs, ds))
    return 1


# --------------------------------------------------------------------------
# mutations of this verifier's own checks
# --------------------------------------------------------------------------

def own_mutations():
    cases = [
        ("PA: definitional on the m-circle", lambda: block_PA(mut="circle")),
        ("PA: circular quadratic part", lambda: block_PA(mut="qwrap")),
        ("PA: slip sign flipped", lambda: block_PA(mut="bsign")),
        ("PA: z rotation shifted", lambda: block_PA(mut="zrot")),
        ("PB: K-IND lag shifted", lambda: block_PB(5, 3, mut="lag")),
        ("PD: induction step off by one", lambda: block_PD(5, 3, mut="step")),
        ("PC: K-EDGE edge sign flipped", lambda: block_PC(5, 3, mut="sign")),
        ("PC: K-EDGE prefix drops s = K", lambda: block_PC(5, 3, mut="prefix")),
        ("PC: K-EDGE at q not dividing k", lambda: block_PC(5, 3, mut="filter")),
        ("PE: d-shift scan starts at K", lambda: block_PE(mut="start")),
        ("PE: d-shift family narrowed", lambda: block_PE(mut="family")),
        ("WZ: constant-word row", lambda: block_WZ(mut="witness")),
    ]
    caught = 0
    for name, fn in cases:
        try:
            fn()
        except AuditError:
            caught += 1
            continue
        raise AuditError("mutation survived: " + name)
    if caught != len(cases):
        raise AuditError("mutations caught %d != %d" % (caught, len(cases)))
    return caught


# --------------------------------------------------------------------------
# mutations of the packet verifier (source-level, on copies only)
# --------------------------------------------------------------------------

# (name, block to call, old text, new text); each old text must occur once.
PACKET_MUTATIONS = [
    ("B: K-IND range drops s = K", "B",
     "for s in range(1, K + 1):\n                if A[s] != B[s]:",
     "for s in range(1, K):\n                if A[s] != B[s]:"),
    ("B: K-IND compares a different k", "B",
     "B = D_all(q, q, G, k, p)",
     "B = D_all(q, q, G, k + 1, p)"),
    ("B: K-IND compares a different G", "B",
     "B = D_all(q, q, G, k, p)",
     "B = D_all(q, q, G + 1, k, p)"),
    ("D: step starts at q", "D",
     "for dd in range(2 * q, d + 1, q):",
     "for dd in range(q, d + 1, q):"),
    ("D: step compares dd + q", "D",
     "B = D_all(q, dd - q, G, k, p)",
     "B = D_all(q, dd + q, G, k, p)"),
    ("C: edge lag K instead of K + q", "C",
     "if Dq[K + q] != want:",
     "if Dq[K] != want:"),
    ("C: edge checked only when cut != 0", "C",
     "if Dq[K + q] != want:",
     "if cr and Dq[K + q] != want:"),
    ("C: q | k filter removed", "C",
     "if k % q and mut != \"edge_any_k\":",
     "if False:"),
    ("E: d-shift scan includes s = K", "E",
     "for s in range(K + 1, m):",
     "for s in range(K, m):"),
    ("E: d-shift family narrowed to D0 = 1", "E",
     "for (q, d, G, k) in family(4, 2):",
     "for (q, d, G, k) in family(4, 1):"),
    ("E: boundary row weakens one p", "E",
     "check(\"E s=K+q\", table[3],\n          [((0, 0), 0, 0), ((0, 1), 2, 3), ((1, 0), 2, 3), ((1, 1), 0, 0)])",
     "check(\"E s=K+q\", table[3],\n          [((0, 0), 0, 0), ((0, 1), 2, 3), ((1, 0), 2, 3)])"),
    ("A: formula range drops the last lag", "A",
     "for s in range(1, m):",
     "for s in range(1, m - 1):"),
    ("A: quadratic part wraps", "A",
     "Q = sum(b[j] * b[j + s] for j in range(m - s))",
     "Q = sum(b[j] * b[(j + s) % m] for j in range(m))"),
    ("F: edge case k = q dropped", "F",
     "(3, 3, 17, 3),   # k = q",
     "(3, 3, 17, 4),   # k = q"),
    ("F: total pin removed", "F",
     "return pin(\"F_\" + tag, lags)",
     "return lags"),
]


def packet_mutations(path):
    src = open(path).read()
    results = []
    for name, block, old, new in PACKET_MUTATIONS:
        if src.count(old) != 1:
            raise AuditError("packet mutation %r: old text occurs %d times"
                             % (name, src.count(old)))
        mutated = src.replace(old, new)
        tmp = os.path.join("/tmp/opencode", "pkt_mut_%d.py" % len(results))
        with open(tmp, "w") as f:
            f.write(mutated)
        spec = importlib.util.spec_from_file_location("pkt_mut_%d" % len(results), tmp)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        fn = getattr(mod, "block_" + block)
        args = {"A": (), "B": (5, 3), "C": (5, 3), "D": (5, 3), "E": (), "F": ()}[block]
        try:
            fn(*args)
        except mod.CheckError as exc:
            results.append((name, "caught", str(exc)[:70]))
        except Exception as exc:  # noqa: BLE001 - any crash is a detected mutation
            results.append((name, "caught(%s)" % type(exc).__name__, str(exc)[:70]))
        else:
            results.append((name, "SURVIVED", ""))
        os.unlink(tmp)
    return results


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main(argv):
    global ACTIVE
    allowed = {"--deep", "--mutate", "--packet-mutations"}
    unknown = [a for a in argv if a not in allowed]
    if unknown:
        print("unknown arguments: %r" % (unknown,))
        return 2
    deep = "--deep" in argv
    mutate = "--mutate" in argv
    packet = "--packet-mutations" in argv
    if deep:
        ACTIVE = DEEP_PINS
    out = []
    out.append(("PA", block_PA()))
    out.append(("PB", block_PB(6 if deep else 5, 4 if deep else 3)))
    out.append(("PD", block_PD(6 if deep else 5, 4 if deep else 3)))
    out.append(("PC", block_PC(6 if deep else 5, 4 if deep else 3)))
    out.append(("PE", block_PE()))
    out.append(("PF", block_PF()))
    out.append(("WB", block_WB()))
    out.append(("WD", block_WD()))
    out.append(("WC", block_WC()))
    out.append(("WE", block_WE()))
    out.append(("WX", block_WX()))
    out.append(("WK", block_WK()))
    out.append(("WL", block_WL()))
    out.append(("WZ", block_WZ()))
    for name, value in out:
        print("%s OK %r" % (name, value))
    if mutate:
        print("M OK %d" % own_mutations())
    if packet:
        for name, verdict, detail in packet_mutations(PACKET):
            print("PM %-45s %-10s %s" % (name, verdict, detail))
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
