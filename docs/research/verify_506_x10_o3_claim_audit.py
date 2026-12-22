#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-claim-506.md (#506 milestone 2, eps=1/20).

Written from scratch for the independent audit R-O3CL.  No code is shared with
docs/research/verify_506_x10_o3_claim.py: the engine below builds the word
explicitly, evaluates the defect from the audited C2-DEFECT formula and, in the
engine block, against the definitional ordered-pair count on the 2m-circle.

Standard library only, exact integers, no randomness, no floating point in any
decision.  Every count is pinned in PINS; every failure raises AuditError and
main() lets it escape (fatal).  --mutate runs this verifier's own semantic
mutations, each of which must be detected.  --packet-mutations treats the
packet verifier as a black box: it applies textual mutations to a temporary
copy and requires each mutated run to exit nonzero.
"""

import math
import os
import subprocess
import sys
import tempfile


class AuditError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise AuditError(msg)


# ------------------------------------------------------------------ engine --

def bit(mask, i, q):
    return (mask >> (i % q)) & 1


def word(mask, q, m):
    return [bit(mask, j, q) for j in range(m)]


def per(mask, q):
    for r in range(1, q + 1):
        if q % r == 0 and all(bit(mask, i, q) == bit(mask, i, r) for i in range(q)):
            return r
    return q


def locus(q, g):
    return [mask for mask in range(1 << q) if g % per(mask, q) == 0]


def cut(mask, q, g):
    return sum(1 for c in range(q) if bit(mask, c, q) != bit(mask, c + g, q))


def data(mask, q, d, G, k):
    m = G + d
    w = word(mask, q, m)
    b = [0] * m
    for j in range(d):
        b[j] = w[G + j] - w[j]
    for x in range(G):
        b[d + x] = w[(x + k) % G] - w[x]
    return m, w, b


def defect(mask, q, d, G, k, cyclic_quad=False):
    """D_s from the audited C2-DEFECT formula (linear part + truncated Q)."""
    m, w, b = data(mask, q, d, G, k)
    D = [0] * m
    for s in range(m):
        lin = 0
        for j in range(m):
            lin += b[j] * (w[(j - s) % m] + w[(j + s) % m])
        quad = 0
        if cyclic_quad:
            for j in range(m):
                quad += b[j] * b[(j + s) % m]
        else:
            for j in range(m - s):
                quad += b[j] * b[j + s]
        D[s] = lin + quad
    return D


def defect_pairs(mask, q, d, G, k):
    """D_s from the definitional ordered 11-pair count on the 2m-circle."""
    m = G + d
    w = word(mask, q, m)
    V = [w[G + j] for j in range(d)] + [w[(x + k) % G] for x in range(G)]
    S = w + V
    T = w + w
    two = 2 * m

    def pairs(X, s):
        total = 0
        for i in range(two):
            total += X[i] * X[(i + s) % two]
        return total

    return [pairs(S, s) - pairs(T, s) for s in range(m)]


def pieces(mask, q, d, G, k, s):
    """The six-piece block split of the audited K-EDGE note, Section 2."""
    m, w, b = data(mask, q, d, G, k)
    lin_ss = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(d))
    lin_tt = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m - k, m))
    q_ss = sum(b[j] * b[j + s] for j in range(d) if j + s < d)
    q_tt = sum(b[j] * b[j + s] for j in range(m - k, m) if j + s < m)
    q_st = sum(b[j] * b[j + s] for j in range(d) if m - k <= j + s < m)
    q_ts = sum(b[j] * b[j + s] for j in range(m - k, m) if j + s < d)
    return lin_ss, lin_tt, q_ss, q_tt, q_st, q_ts


# ------------------------------------------------------------------ blocks --

def block_engine(mut=None):
    """C2-DEFECT formula against the definitional 2m-circle pair count."""
    inst = [(3, 6, 14, 2), (4, 4, 23, 3), (5, 10, 31, 2), (6, 12, 29, 5)]
    n = 0
    for q, d, G, k in inst:
        m = G + d
        for mask in range(1 << q):
            got = defect(mask, q, d, G, k, cyclic_quad=(mut == "engine_cyclic_Q"))
            want = defect_pairs(mask, q, d, G, k)
            need(got == want, "engine mismatch at %r mask=%d" % ((q, d, G, k), mask))
            n += m
    return {"engine": n}


def block_slide(mut=None):
    """Lemma SLIDE: E_s = sum_{t<h} F_{s+t g}, h = q/g, on the g-subcube."""
    inst = [(6, 6, 35, 2), (8, 16, 41, 6), (9, 9, 47, 3), (10, 20, 53, 6)]
    n = 0
    short_seen = 0
    for q, d, G, k in inst:
        g = math.gcd(q, k)
        need(g < q, "slide instance is not a proper stratum")
        h = q // g
        for mask in locus(q, g):
            D = defect(mask, q, d, G, k)
            F = [0] * (G - g)
            for r in range(1, G - g):
                F[r] = D[r + g] - D[r]
            for s in range(1, G - q):
                lhs = D[s + q] - D[s]
                if mut == "slide_short":
                    # statement-level mutation: h-1 terms instead of h
                    need(sum(F[s + t * g] for t in range(h - 1)) == lhs,
                         "slide-short mutation not exposed at %r mask=%d s=%d"
                         % ((q, d, G, k), mask, s))
                else:
                    rhs = sum(F[s + t * g] for t in range(h))
                    need(lhs == rhs, "slide fails at %r mask=%d s=%d" % ((q, d, G, k), mask, s))
                n += 1
    return {"slide": n}


def block_tailcross(mut=None):
    """TAIL-VANISH-GEN, CROSS-GEN and the six-piece split, k >= q, stratum."""
    qs = [4, 5, 6]
    Ts = [6]
    rhosel = [0, 1, -1]
    checks = 0
    tail = 0
    cross = 0
    split = 0
    for q in qs:
        d = q
        for T in Ts:
            for rr in rhosel:
                rho = rr % q
                G = q * T + rho
                if G <= 5 * d:
                    continue
                for k in range(q, G):
                    g = math.gcd(q, k)
                    K = G - k
                    for mask in locus(q, g):
                        D = defect(mask, q, d, G, k)
                        cv = cut(mask, q, rho)
                        for s in range(1, K + q + 1):
                            lin_ss, lin_tt, q_ss, q_tt, q_st, q_ts = pieces(mask, q, d, G, k, s)
                            need(lin_ss + lin_tt + q_ss + q_tt + q_st + q_ts == D[s],
                                 "split fails at %r mask=%d s=%d" % ((q, d, G, k), mask, s))
                            split += 1
                            if mut == "tail_drop":
                                # statement-level mutation: one tail term dropped
                                m, w, b = data(mask, q, d, G, k)
                                alt = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m])
                                          for j in range(m - k, m - 1))
                                need(alt + q_tt == 0,
                                     "tail-drop mutation not exposed at %r mask=%d s=%d"
                                     % ((q, d, G, k), mask, s))
                            else:
                                need(lin_tt + q_tt == 0,
                                     "TAIL-VANISH-GEN fails at %r mask=%d s=%d"
                                     % ((q, d, G, k), mask, s))
                            tail += 1
                            if s <= K:
                                need(q_st == 0 and q_ts == 0,
                                     "CROSS-GEN (s<=K) fails at %r mask=%d s=%d"
                                     % ((q, d, G, k), mask, s))
                                cross += 1
                            if s == K + q:
                                want = cv if mut == "cross_wrong" else -cv
                                need(q_st == want and q_ts == 0,
                                     "CROSS-GEN (s=K+q) fails at %r mask=%d s=%d"
                                     % ((q, d, G, k), mask, s))
                                cross += 1
                            checks += 1
    return {"tailcross": checks, "tail": tail, "cross": cross, "split": split}


def block_kedgestrat(mut=None):
    """K-EDGE-STRAT: D_s = 0 (s <= K) and D_{K+q} = -cut_rho for k >= q."""
    qs = [3, 4, 5]
    D0s = [1, 2]
    Ts = [6, 11]
    rhosel = [0, 1]
    inst = 0
    lags = 0
    edges = 0
    nz = 0
    for q in qs:
        for D0 in D0s:
            d = q * D0
            for T in Ts:
                for rr in rhosel:
                    rho = rr % q
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(q, G):
                        g = math.gcd(q, k)
                        K = G - k
                        inst += 1
                        cube = range(1 << q) if mut == "kedgestrat_cube" else locus(q, g)
                        for mask in cube:
                            D = defect(mask, q, d, G, k)
                            cv = cut(mask, q, rho)
                            if cv:
                                nz += 1
                            for s in range(1, K + 1):
                                need(D[s] == 0, "K-EDGE-STRAT (a) fails at %r mask=%d s=%d"
                                     % ((q, d, G, k), mask, s))
                                lags += 1
                            want = cv if mut == "edge_sign" else -cv
                            need(D[K + q] == want,
                                 "K-EDGE-STRAT (b) fails at %r mask=%d" % ((q, d, G, k), mask))
                            edges += 1
    return {"kedgestrat_inst": inst, "kedgestrat_lags": lags,
            "kedgestrat_edges": edges, "kedgestrat_nz": nz}


def block_claim_s(mut=None):
    """Claim S on a scanned family: E-zero stratum word => b = 0 and cut = 0."""
    qs = [3, 4, 5, 6]
    D0s = [1, 2]
    T = 7
    rhosel = [0, 1, -1]
    inst = 0
    words = 0
    ezero = 0
    for q in qs:
        for D0 in D0s:
            d = q * D0
            for rr in rhosel:
                rho = rr % q
                G = q * T + rho
                if G <= 5 * d:
                    continue
                for k in range(1, G):
                    g = math.gcd(q, k)
                    inst += 1
                    cube = range(1 << q) if mut == "claim_drop_stratum" else locus(q, g)
                    for mask in cube:
                        words += 1
                        D = defect(mask, q, d, G, k)
                        top = G - q - (1 if mut == "claim_erange" else 0)
                        if not all(D[s + q] == D[s] for s in range(1, top)):
                            continue
                        ezero += 1
                        m, w, b = data(mask, q, d, G, k)
                        cv = cut(mask, q, rho)
                        need(all(x == 0 for x in b) and cv == 0,
                             "Claim S fails at %r mask=%d" % ((q, d, G, k), mask))
    return {"claim_inst": inst, "claim_words": words, "claim_ezero": ezero}


def block_low(mut=None):
    """CLAIM-S-LOW chain for k < q and 2 <= g < q."""
    qs = [5, 6, 7, 8]
    D0s = [1, 2]
    Ts = [6, 7]
    rhosel = [0, 1]
    cases = 0
    ezero = 0
    steps = 0
    for q in qs:
        for D0 in D0s:
            d = q * D0
            for T in Ts:
                for rr in rhosel:
                    rho = rr % q
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(1, q):
                        g = math.gcd(q, k)
                        if g in (1, q):
                            continue
                        K = G - k
                        need(K - g >= q - 1, "low: seed range not longer than q")
                        for mask in locus(q, g):
                            cases += 1
                            D = defect(mask, q, d, G, k)
                            top = G - q - (1 if mut == "low_erange" else 0)
                            if not all(D[s + q] == D[s] for s in range(1, top)):
                                continue
                            ezero += 1
                            F = [0] * (G - g)
                            for r in range(1, G - g):
                                F[r] = D[r + g] - D[r]
                            for s in range(1, G - q - g):
                                lhs = F[s]
                                rhs = F[s + q]
                                need(lhs == rhs, "low: (5.1) fails at %r mask=%d s=%d"
                                     % ((q, d, G, k), mask, s))
                                steps += 1
                            for r in range(1, K - g + 1):
                                need(F[r] == 0, "low: seed fails at %r mask=%d r=%d"
                                     % ((q, d, G, k), mask, r))
                            for r in range(1, G - g):
                                need(F[r] == 0, "low: propagation fails at %r mask=%d r=%d"
                                     % ((q, d, G, k), mask, r))
    return {"low_cases": cases, "low_ezero": ezero, "low_steps": steps}


def block_cert(mut=None):
    """q | k at L = G: zero-set equivalence and both linear certificates."""
    qs = [3, 4, 5]
    D0s = [1, 2]
    T = 6
    rhosel = [0, 1, -1]
    inst = 0
    words = 0
    ezero = 0
    nz = 0
    single = 0
    band_n = 0
    for q in qs:
        for D0 in D0s:
            d = q * D0
            for rr in rhosel:
                rho = rr % q
                G = q * T + rho
                if G <= 5 * d:
                    continue
                for k in range(q, G, q):
                    K = G - k
                    inst += 1
                    for mask in range(1 << q):
                        words += 1
                        D = defect(mask, q, d, G, k)
                        cv = cut(mask, q, rho)
                        if cv:
                            nz += 1
                        m, w, b = data(mask, q, d, G, k)
                        ez = all(D[s + q] == D[s] for s in range(1, G - q))
                        bz = not any(b)
                        if ez:
                            ezero += 1
                        need(ez == (cv == 0) == bz,
                             "cert: zero-set equivalence fails at %r mask=%d" % ((q, d, G, k), mask))
                        if k >= 2 * q:
                            kk = K + 1 if mut == "cert_K_shift" else K
                            need(cv == -(D[kk + q] - D[kk]),
                                 "cert: single-form certificate fails at %r mask=%d"
                                 % ((q, d, G, k), mask))
                            single += 1
                        else:
                            lo = K - q + 1 + (1 if mut == "cert_band_shift" else 0)
                            band = sum(D[s + q] - D[s] for s in range(lo, G - q))
                            need(cv == 2 * band,
                                 "cert: band certificate fails at %r mask=%d" % ((q, d, G, k), mask))
                            band_n += 1
    return {"cert_inst": inst, "cert_words": words, "cert_ezero": ezero,
            "cert_nz": nz, "cert_single": single, "cert_band": band_n}


def block_witness(mut=None):
    """The exact all-L witness and the minimality scan over every admissible L <= m."""
    q, d, G, k, L, mask = 2, 2, 17, 2, 16, 1
    if mut == "witness_L":
        L = 15
    if mut == "witness_word":
        mask = 2
    m = G + d
    need(5 * m < 6 * L, "witness not admissible")
    need(L <= m, "witness L > m")
    D = defect(mask, q, d, G, k)
    for s in range(1, L - q):
        need(D[s + q] == D[s], "witness E_s != 0 at s=%d" % s)
    want_cut = 3 if mut == "witness_cut" else 2
    need(cut(mask, q, G % q) == want_cut, "witness cut != %d" % want_cut)
    m2, w, b = data(mask, q, d, G, k)
    need([(i, b[i]) for i in range(m2) if b[i]] == [(0, -1), (1, 1), (17, 1), (18, -1)],
         "witness b support/value mismatch")
    need(per(mask, q) == q, "witness is not primitive at q")
    # minimality: no bad word for q <= 4, D0 <= 2, G < 17, every rho, every k
    # with q | k, every admissible L <= m (the packet verifier pins only L <= G).
    small = 0
    ezero = 0
    for qq in [2, 3, 4]:
        for D0 in [1, 2]:
            dd = qq * D0
            for GG in range(1, 17):
                if GG <= 5 * dd:
                    continue
                mm = GG + dd
                for rho in range(qq):
                    for kk in range(1, GG):
                        if kk % qq:
                            continue
                        lo = max(2 * qq, (5 * mm) // 6 + 1)
                        for LL in range(lo, mm + 1):
                            if 5 * mm >= 6 * LL:
                                continue
                            for pp in range(1 << qq):
                                DD = defect(pp, qq, dd, GG, kk)
                                ok = all(DD[s + qq] == DD[s] for s in range(1, LL - qq))
                                if ok:
                                    ezero += 1
                                    need(cut(pp, qq, GG % qq) == 0,
                                         "witness: bad word below G=17 at %r" % ((qq, dd, GG, kk, LL, pp),))
                                small += 1
    return {"witness_small": small, "witness_ezero": ezero}


# --------------------------------------------------------------- mutations --

MUTATIONS = [
    ("engine", block_engine, "engine_cyclic_Q"),
    ("slide", block_slide, "slide_short"),
    ("tail", block_tailcross, "tail_drop"),
    ("cross", block_tailcross, "cross_wrong"),
    ("kedgestrat", block_kedgestrat, "edge_sign"),
    ("kedgestrat", block_kedgestrat, "kedgestrat_cube"),
    ("claimS", block_claim_s, "claim_drop_stratum", "survive"),
    ("claimS", block_claim_s, "claim_erange"),
    ("low", block_low, "low_erange"),
    ("cert", block_cert, "cert_K_shift"),
    ("cert", block_cert, "cert_band_shift"),
    ("witness", block_witness, "witness_L"),
    ("witness", block_witness, "witness_cut"),
    ("witness", block_witness, "witness_word"),
]

PINS = {
    "engine": 4528,
    "slide": 704,
    "tailcross": 52606,
    "tail": 52606,
    "cross": 41702,
    "split": 52606,
    "kedgestrat_inst": 609,
    "kedgestrat_lags": 82968,
    "kedgestrat_edges": 3968,
    "kedgestrat_nz": 1450,
    "claim_inst": 384,
    "claim_words": 3272,
    "claim_ezero": 1524,
    "low_cases": 160,
    "low_ezero": 104,
    "low_steps": 3712,
    "cert_inst": 51,
    "cert_words": 952,
    "cert_ezero": 352,
    "cert_nz": 600,
    "cert_single": 784,
    "cert_band": 168,
    "witness_small": 1344,
    "witness_ezero": 768,
}


# --------------------------------------------- further packet mutations ----

PACKET = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_506_x10_o3_claim.py")

# (name, exact old text, exact new text, expected outcome)
# "fail" = the mutated packet verifier must exit nonzero.
PACKET_MUTATIONS = [
    ("pin_A", '"A_checks": 692,', '"A_checks": 693,', "fail"),
    ("pin_E", '"E_ezero": 976,', '"E_ezero": 977,', "fail"),
    ("engine_bit", "return (p >> (i % q)) & 1", "return (p >> (i % (q + 1))) & 1", "fail"),
    ("cut_off", "bit(p, c, q) != bit(p, c + g, q)", "bit(p, c, q) != bit(p, c + g + 1, q)", "fail"),
    ("slide_range", "for s in range(1, G - q):", "for s in range(1, G - q - 1):", "fail"),
    ("F_period", "check(F[s] == F[s + q],", "check(F[s] == F[s + g],", "survive"),
    ("E_range", "if not all(D[s + q] == D[s] for s in range(1, G - q)):",
     "if not all(D[s + q] == D[s] for s in range(1, G - q - 1)):", "fail"),
    ("K_range", "for s in range(1, K + 1):", "for s in range(1, K + 2):", "fail"),
    ("edge_index", "val = D[K + q]", "val = D[K + q + 1]", "fail"),
    ("cert_split", "if k >= 2 * q:", "if k >= q:", "survive"),
    ("witness_L_inadmissible", "q, d, G, k, L, p = 2, 2, 17, 2, 16, 1",
     "q, d, G, k, L, p = 2, 2, 17, 2, 15, 1", "fail"),
    ("witness_word", "q, d, G, k, L, p = 2, 2, 17, 2, 16, 1",
     "q, d, G, k, L, p = 2, 2, 17, 2, 16, 2", "survive"),
    ("claim_drop_stratum",
     "                    for p in stratum_words(q, g):\n                        D, b, _ = Dlist(p, q, d, G, k)",
     "                    for p in full_words(q):\n                        D, b, _ = Dlist(p, q, d, G, k)", "survive"),
    ("claim_weak_conj", "check(all(x == 0 for x in b) and cv == 0,",
     "check(all(x == 0 for x in b) or cv == 0,", "survive"),
    ("cert_zero_only", "check(Ezero == (cv == 0) == bzero,",
     "check(Ezero == (cv == 0),", "survive"),
    ("scan_up_to_m", "for LL in range(max(2 * qq, (5 * mm) // 6 + 1), GG + 1):",
     "for LL in range(max(2 * qq, (5 * mm) // 6 + 1), mm + 1):", "fail"),
]


def packet_mutations():
    src = open(PACKET).read()
    results = []
    for name, old, new, want in PACKET_MUTATIONS:
        need(src.count(old) == 1, "packet mutation %s: text not unique (%d)" % (name, src.count(old)))
        mutated = src.replace(old, new)
        fd, path = tempfile.mkstemp(suffix=".py", dir=os.path.dirname(PACKET))
        try:
            with os.fdopen(fd, "w") as fh:
                fh.write(mutated)
            proc = subprocess.run([sys.executable, path], capture_output=True, text=True)
            got = "fail" if proc.returncode != 0 else "survive"
            results.append((name, want, got, (proc.stderr.strip().splitlines() or [""])[-1]))
        finally:
            os.unlink(path)
    return results


# --------------------------------------------------------------------- main --

def run_block(fn, mut=None):
    counts = fn(mut)
    for name, value in counts.items():
        need(PINS[name] == value, "pin %s: %d != %d" % (name, value, PINS[name]))
    return counts


def main(argv):
    if "--packet-mutations" in argv:
        results = packet_mutations()
        bad = [(name, want, got) for name, want, got, _ in results if want != got]
        for name, want, got, last in results:
            print("%-24s expected %-7s got %-7s %s" % (name, want, got, last))
        if bad:
            print("PACKET MUTATIONS: %d unexpected" % len(bad))
            return 1
        print("OK packet mutations %d/%d as expected" % (len(results), len(results)))
        return 0
    if "--mutate" in argv:
        caught = 0
        survivors = 0
        bad = 0
        for entry in MUTATIONS:
            name, fn, mut = entry[:3]
            expect = entry[3] if len(entry) > 3 else "caught"
            try:
                fn(mut)
            except AuditError:
                got = "caught"
            else:
                got = "survive"
            if got == "caught":
                caught += 1
            else:
                survivors += 1
            if got != expect:
                bad += 1
                print("UNEXPECTED", got, name, mut)
        if bad:
            print("MUTATIONS: %d unexpected outcomes" % bad)
            return 1
        print("OK mutations %d caught, %d expected survivor(s), %d/%d as expected"
              % (caught, survivors, caught + survivors, len(MUTATIONS)))
        return 0
    all_counts = {}
    for fn in (block_engine, block_slide, block_tailcross, block_kedgestrat,
               block_claim_s, block_low, block_cert, block_witness):
        all_counts.update(run_block(fn))
    print("OK", sum(all_counts.values()), "counted checks;",
          ", ".join("%s=%d" % item for item in sorted(all_counts.items())))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
