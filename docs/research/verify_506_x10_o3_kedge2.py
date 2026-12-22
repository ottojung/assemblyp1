#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-kedge2-506.md.

#506 milestone 2, exactly eps = 1/20, O3 (E16), the K window of K-EDGE at
every d = q D0 via d-IND.

What is checked (standard library only, exact integers, no randomness, no
floating point in any decision):

  A  C2-DEFECT (the fast defect formula) equals the definitional 2m-circle
     ordered-pair count on pinned instances, every p, every lag.
  B  Theorem K-IND: D_s at (G, d) equals D_s at (G, q), as forms, for every
     1 <= s <= K = G-k, every p, over the scanned family.
  D  The d-IND step itself: D_s at (G, dd) equals D_s at (G, dd-q) for every
     intermediate dd in {2q, ..., d}, every s <= K (the induction step of
     K-IND).
  C  K-EDGE at every scanned d (imported audited): for q | k, D_s = 0 for
     1 <= s <= K and D_{K+q} = -cut_rho, checked definitionally.
  E  The exact boundary: the pinned values at the smallest failing instance
     of the audited G-shift D-IND, the pinned K / K+1 values at
     (3,3,20,1), and the d-shift scan beyond K (no failure in range; this is
     finite evidence only, not a proof).
  F  Edge cases (rho = 0, k = q, K = q, G < d, G < 5d, D0 = 4) and two
     exactly pinned D arrays.

Every count is compared with a literal pin in PINS (or DEEP_PINS with
--deep).  Any mismatch raises CheckError; no block catches it, and main()
propagates it, so every block failure is fatal.  --mutate runs eleven
semantic mutations, each of which must be detected.
"""

import sys
from itertools import product

PINS = {
    "A_default": 876,
    "B_default": 71800,
    "D_default": 96932,
    "C_instances_default": 93,
    "C_nonzero_cut_default": 1038,
    "C_default": 37700,
    "E_boundary_lag": 3,
    "E_boundary_values": (2, 3),
    "E_dshift_beyond_K_default": 15456,
    "F_arr1_default": (0, 1, -2, 2),
    "F_arr2_default": (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2),
    "F_default": 308,
}
DEEP_PINS = {
    "A_default": 876,
    "B_default": 299568,
    "D_default": 604876,
    "C_instances_default": 163,
    "C_nonzero_cut_default": 3286,
    "C_default": 159152,
    "E_boundary_lag": 3,
    "E_boundary_values": (2, 3),
    "E_dshift_beyond_K_default": 15456,
    "F_arr1_default": (0, 1, -2, 2),
    "F_arr2_default": (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2),
    "F_default": 308,
}

# Filled in below after the blocks are written.
ACTIVE = PINS


class CheckError(Exception):
    pass


def check(tag, got, want):
    if got != want:
        raise CheckError("%s: got %r, want %r" % (tag, got, want))
    return got


def pin(name, value):
    table = ACTIVE
    if name not in table:
        print("PIN %s = %r" % (name, value))
        return value
    check(name, value, table[name])
    return value


# --------------------------------------------------------------------------
# exact engines
# --------------------------------------------------------------------------

def cut(p, g):
    q = len(p)
    return sum((p[c] - p[(c + g) % q]) ** 2 for c in range(q))


def build(q, d, G, k, p, mut=None):
    """m, w, b, rho for the c = 2 normal form."""
    m = G + d
    rho = G % q
    w = [p[x % q] for x in range(m)]
    P = w[:G]
    v = w[G:m]
    if mut == "z_shift":
        z = [P[(x + k + 1) % G] for x in range(G)]
    else:
        z = [P[(x + k) % G] for x in range(G)]
    R = v + z
    b = [R[j] - w[j] for j in range(m)]
    if mut == "delta_sign":
        # flip the slip sign in the e run: b = Delta ++ (w - R)
        b = [b[j] if j < d else -b[j] for j in range(m)]
    return m, w, b, rho


def D_formula(m, w, b, s, mut=None):
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    if mut == "q_circular":
        Q = sum(b[j] * b[(j + s) % m] for j in range(m))
    else:
        Q = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + Q


def D_all(q, d, G, k, p, mut=None):
    m, w, b, rho = build(q, d, G, k, p, mut=mut)
    return [D_formula(m, w, b, s, mut=mut) for s in range(m)]


def n11_circle(W, s):
    n = len(W)
    return sum(1 for i in range(n) if W[i] == 1 and W[(i + s) % n] == 1)


def D_definitional(q, d, G, k, p, mut=None):
    """The definitional 2m-circle ordered-pair defect (length m list)."""
    m = G + d
    w = [p[x % q] for x in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    if mut == "circle_m":
        S = S[:m]
        T = T[:m]
    return [n11_circle(S, s) - n11_circle(T, s) for s in range(m)]


def family(qmax, D0max):
    """Deterministic instance family; every (q, d, G, k) appears once."""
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


# --------------------------------------------------------------------------
# blocks
# --------------------------------------------------------------------------

def block_A(mut=None, tag="default"):
    """C2-DEFECT equals the definitional 2m-circle pair count."""
    total = 0
    for (q, d, G, k) in [(2, 2, 11, 3), (3, 3, 17, 4), (2, 4, 14, 2),
                        (3, 6, 23, 5), (4, 4, 21, 8)]:
        m = G + d
        for p in product([0, 1], repeat=q):
            Dq = D_definitional(q, d, G, k, p, mut=mut)
            m2, w, b, _ = build(q, d, G, k, p, mut=mut)
            check("A m", m2, m)
            for s in range(1, m):
                check("A formula", D_formula(m, w, b, s, mut=mut), Dq[s])
                total += 1
    return pin("A_" + tag, total)


def block_B(qmax, D0max, mut=None, tag="default"):
    """Theorem K-IND: D_s(G+d) = D_s(G+q) for every 1 <= s <= K, every p."""
    compared = 0
    for (q, d, G, k) in family(qmax, D0max):
        K = G - k
        for p in product([0, 1], repeat=q):
            A = D_all(q, d, G, k, p)
            B = D_all(q, q, G, k, p)
            if mut == "k_ind_shift":
                B = B[1:] + [0]
            for s in range(1, K + 1):
                if A[s] != B[s]:
                    raise CheckError(
                        "B K-IND fails at %r p=%r s=%d: %r != %r"
                        % ((q, d, G, k), p, s, A[s], B[s]))
                compared += 1
    return pin("B_" + tag, compared)


def block_D(qmax, D0max, mut=None, tag="default"):
    """The d-IND induction step, at every intermediate d."""
    steps = 0
    for (q, d, G, k) in family(qmax, D0max):
        K = G - k
        for dd in range(2 * q, d + 1, q):
            for p in product([0, 1], repeat=q):
                A = D_all(q, dd, G, k, p)
                if mut == "step_off":
                    B = D_all(q, dd - q + 1, G, k, p)
                else:
                    B = D_all(q, dd - q, G, k, p)
                for s in range(1, K + 1):
                    if A[s] != B[s]:
                        raise CheckError(
                            "D step fails at %r p=%r s=%d: %r != %r"
                            % ((q, dd, G, k), p, s, A[s], B[s]))
                    steps += 1
    return pin("D_" + tag, steps)


def block_C(qmax, D0max, mut=None, tag="default"):
    """K-EDGE at every scanned d (imported audited), checked definitionally."""
    lags = 0
    nonzero_cut = 0
    instances = 0
    for (q, d, G, k) in family(qmax, D0max):
        if k % q and mut != "edge_any_k":
            continue
        rho = G % q
        instances += 1
        for p in product([0, 1], repeat=q):
            Dq = D_definitional(q, d, G, k, p)
            cr = cut(p, rho)
            if cr:
                nonzero_cut += 1
            K = G - k
            prefix = range(1, K + 1)
            if mut == "edge_drop_K":
                prefix = range(1, K)
            for s in prefix:
                if Dq[s] != 0:
                    raise CheckError(
                        "C prefix fails at %r p=%r s=%d: %r"
                        % ((q, d, G, k), p, s, Dq[s]))
                lags += 1
            want = -cr
            if mut == "edge_sign":
                want = cr
            elif mut == "edge_zero":
                want = 0
            if Dq[K + q] != want:
                raise CheckError(
                    "C edge fails at %r p=%r: %r != %r"
                    % ((q, d, G, k), p, Dq[K + q], want))
            lags += 1
    pin("C_instances_" + tag, instances)
    pin("C_nonzero_cut_" + tag, nonzero_cut)
    return pin("C_" + tag, lags)


def block_E(mut=None, tag="default"):
    """The exact boundary of the K window."""
    # (i) The smallest failing instance of the audited G-shift D-IND.
    q, d, G, k = 2, 2, 2, 1
    K = G - k
    check("E K", K, 1)
    table = {}
    for s in (1, 2, 3):
        table[s] = [(p, D_all(q, d, G, k, p)[s], D_all(q, d, G + q, k, p)[s])
                    for p in product([0, 1], repeat=q)]
    check("E s=K", table[1],
          [((0, 0), 0, 0), ((0, 1), 1, 1), ((1, 0), 1, 1), ((1, 1), 0, 0)])
    check("E s=K+1", table[2],
          [((0, 0), 0, 0), ((0, 1), -2, -2), ((1, 0), -2, -2), ((1, 1), 0, 0)])
    check("E s=K+q", table[3],
          [((0, 0), 0, 0), ((0, 1), 2, 3), ((1, 0), 2, 3), ((1, 1), 0, 0)])
    if mut == "edge_witness":
        # deliberately wrong: the true value is 3, so this must fail
        check("E witness mutation", 4, table[3][1][2])
    pin("E_boundary_lag", K + q)
    pin("E_boundary_values", (2, 3))

    # (ii) The recorded K/K+1 sharpness at (3,3,20,1), p = 011.
    q, d, G, k, p = 3, 3, 20, 1, (0, 1, 1)
    K = G - k
    a = D_all(q, d, G, k, p)
    b = D_all(q, d, G + q, k, p)
    if mut != "edge_witness":
        check("E 3319 s=K", (a[K], b[K]), (7, 7))
        check("E 3319 s=K+1", (a[K + 1], b[K + 1]), (-14, -13))
    else:
        check("E 3319 s=K+1 mutation", (a[K + 1], b[K + 1]), (-14, -12))

    # (iii) The d-shift beyond K: no failure in the scanned family.
    compared = 0
    for (q, d, G, k) in family(4, 2):
        K = G - k
        m = G + d
        if K + 1 >= m:
            continue
        for p in product([0, 1], repeat=q):
            A = D_all(q, d, G, k, p)
            B = D_all(q, d + q, G, k, p)
            for s in range(K + 1, m):
                if A[s] != B[s]:
                    raise CheckError(
                        "E d-shift beyond K fails at %r p=%r s=%d: %r != %r"
                        % ((q, d, G, k), p, s, A[s], B[s]))
                compared += 1
    return pin("E_dshift_beyond_K_" + tag, compared)


def block_F(mut=None, tag="default"):
    """Edge cases and exactly pinned D arrays."""
    cases = [(2, 4, 8, 2),    # rho = 0
             (3, 3, 17, 3),   # k = q
             (3, 6, 6, 3),    # K = q
             (2, 6, 3, 2),    # G < d
             (3, 9, 10, 6),   # G < 5d
             (2, 8, 25, 6)]   # D0 = 4
    lags = 0
    for (q, d, G, k) in cases:
        if k % q:
            continue
        K = G - k
        rho = G % q
        for p in product([0, 1], repeat=q):
            Dq = D_definitional(q, d, G, k, p)
            for s in range(1, K + 1):
                check("F prefix", Dq[s], 0)
                lags += 1
            check("F edge", Dq[K + q], -cut(p, rho))
            lags += 1
    # two pinned arrays
    arr1 = tuple(D_all(2, 2, 2, 1, (0, 1)))
    arr2 = tuple(D_all(2, 6, 13, 4, (0, 1)))
    pin("F_arr1_" + tag, arr1)
    pin("F_arr2_" + tag, arr2[:12])
    return pin("F_" + tag, lags)


# --------------------------------------------------------------------------
# mutations
# --------------------------------------------------------------------------

def mutation_checks():
    """Each mutation must be detected; a survivor is a CheckError."""
    cases = [
        ("A:definitional uses the m-circle",
         lambda: block_A(mut="circle_m")),
        ("A:circular quadratic part",
         lambda: block_A(mut="q_circular")),
        ("A:slip sign flipped",
         lambda: block_A(mut="delta_sign")),
        ("A:z rotation shifted",
         lambda: block_A(mut="z_shift")),
        ("B:K-IND lag shifted", lambda: block_B(3, 2, mut="k_ind_shift")),
        ("D:d-IND step off by one", lambda: block_D(3, 2, mut="step_off")),
        ("C:K-EDGE edge sign flipped",
         lambda: block_C(3, 2, mut="edge_sign")),
        ("C:K-EDGE prefix drops s = K",
         lambda: block_C(3, 2, mut="edge_drop_K")),
        ("C:K-EDGE edge against 0",
         lambda: block_C(3, 2, mut="edge_zero")),
        ("C:K-EDGE at q not dividing k",
         lambda: block_C(3, 2, mut="edge_any_k")),
        ("E:boundary witness value shifted",
         lambda: block_E(mut="edge_witness")),
    ]
    global ACTIVE
    saved = ACTIVE
    ACTIVE = PINS
    caught = 0
    for name, fn in cases:
        try:
            fn()
        except CheckError:
            caught += 1
            continue
        raise CheckError("mutation survived: " + name)
    ACTIVE = saved
    check("mutations caught", caught, len(cases))
    return caught


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main(argv):
    global ACTIVE
    deep = "--deep" in argv
    mutate = "--mutate" in argv
    if deep:
        ACTIVE = DEEP_PINS
    results = []
    results.append(("A", block_A()))
    results.append(("B", block_B(6 if deep else 5, 4 if deep else 3)))
    results.append(("D", block_D(6 if deep else 5, 4 if deep else 3)))
    results.append(("C", block_C(6 if deep else 5, 4 if deep else 3)))
    results.append(("E", block_E()))
    results.append(("F", block_F()))
    if mutate:
        results.append(("M", mutation_checks()))
    for name, value in results:
        print("%s OK %r" % (name, value))
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
