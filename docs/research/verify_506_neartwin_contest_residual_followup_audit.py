#!/usr/bin/env python3
"""Independent audit verifier for neartwin-contest-residual-followup-506.md.

This is an independent recheck (not a copy of the packet verifier). It
recomputes the key claims: constants, D formula for the two-block family,
clean D_B asymptotic, and noisy D_B(q_S,q_g) on the 30 small instances.

Scope: exactly epsilon=1/20. No closure claim.

Run:
  python3 -I docs/research/verify_506_neartwin_contest_residual_followup_audit.py
  python3 -I docs/research/verify_506_neartwin_contest_residual_followup_audit.py --mutate
"""
from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80
MUTATE = "--mutate" in sys.argv

EPS = Fraction(1, 20)
LAMBDA = Fraction(14, 15)
C_DEFAULT = 3 * 10**14
V5 = Fraction(45472, 855)
C_B_COEFF = math.log(2) / (684 * float(V5))
C_CB = C_DEFAULT * C_B_COEFF
KAPPA = 18.08 / C_CB

ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}


def check(name, cond):
    if not cond:
        raise AssertionError(name)
    return 1


def K1():
    K = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for x in range(4):
        for y in range(4):
            K[y][x] = (LAMBDA + (Fraction(1) - LAMBDA) / 4) if x == y else ((Fraction(1) - LAMBDA) / 4)
    return K


K = K1()
Kf = [[float(K[y][x]) for x in range(4)] for y in range(4)]


def all_words(L):
    if L == 0:
        yield ()
        return
    for t in all_words(L - 1):
        for a in range(4):
            yield t + (a,)


def cyclic_windows(word, L):
    h = len(word)
    ww = word + word
    return [tuple(ww[i:i + L]) for i in range(h)]


def window_law(word, L):
    wins = cyclic_windows(word, L)
    h = len(wins)
    d = {}
    for w in wins:
        d[w] = d.get(w, Fraction(0)) + Fraction(1, h)
    return d


def make_two_block(B):
    assert B % 2 == 0
    p = B // 2
    q = B // 2 - 1
    S = (IDX['A'],) * p + (IDX['C'],) * q
    g = (IDX['A'],) * (p - 1) + (IDX['C'],) * (q - 1)
    assert len(S) == B - 1
    assert len(g) == B - 3
    return S, g


def clean_DB_two_block(L, B):
    p = B // 2
    q = B // 2 - 1
    h = p + q
    hp = p + q - 2
    a = Decimal((p - L + 1) * (p - L))
    b = Decimal((q - L + 1) * (q - L))
    num = a.sqrt() + b.sqrt() + Decimal(2 * (L - 1))
    den = (Decimal(h) * Decimal(hp)).sqrt()
    bc = num / den
    return float(-bc.ln()), float(bc)


def noisy_read_law(word, L):
    p = window_law(word, L)
    support = list(p.items())
    q = {}
    for y in all_words(L):
        s = 0.0
        for x, px in support:
            prob = float(px)
            ok = True
            for yi, xi in zip(y, x):
                prob *= Kf[yi][xi]
                if prob == 0.0:
                    ok = False
                    break
            if ok and prob != 0.0:
                s += prob
        if s > 0.0:
            q[y] = s
    return q


def D_B(q1, q2):
    keys = set(q1) | set(q2)
    bc = 0.0
    for y in keys:
        a = q1.get(y, 0.0)
        b = q2.get(y, 0.0)
        if a > 0.0 and b > 0.0:
            bc += math.sqrt(a * b)
    bc = min(1.0, max(0.0, bc))
    if bc <= 0.0:
        return float('inf'), bc
    return -math.log(bc), bc


def TV(q1, q2):
    keys = set(q1) | set(q2)
    return 0.5 * sum(abs(q1.get(y, 0.0) - q2.get(y, 0.0)) for y in keys)


def acount_marginal(q, L):
    m = [0.0] * (L + 1)
    for y, prob in q.items():
        m[sum(1 for yi in y if yi == IDX['A'])] += prob
    return m


def check_constants():
    checks = 0
    checks += check("kappa in range", 3.162e-9 < KAPPA < 3.164e-9)
    checks += check("C*cB in range", 5.71e9 < C_CB < 5.72e9)
    checks += check("lambda", LAMBDA == Fraction(14, 15))
    checks += check("eps", EPS == Fraction(1, 20))
    # channel sanity
    for x in range(4):
        checks += check(f"row sum {x}", sum(K[y][x] for y in range(4)) == Fraction(1, 1))
        checks += check(f"diag {x}", K[x][x] == Fraction(57, 60))
        for y in range(4):
            if y != x:
                checks += check(f"offdiag {x},{y}", K[y][x] == Fraction(1, 60))
    return checks


def check_d_formula():
    checks = 0
    for B in [10, 12, 20, 50, 100]:
        for L in [2, 3, 4, 5, min(8, B // 2 - 2)]:
            if L < 2 or L > B // 2 - 2:
                continue
            S, g = make_two_block(B)
            pS = window_law(S, L)
            pg = window_law(g, L)
            h = len(S)
            hp = len(g)
            lcm = h * hp
            Awin = (IDX['A'],) * L
            Cwin = (IDX['C'],) * L
            expected = {Awin: Fraction(2 * L - 3, lcm), Cwin: Fraction(2 * L - 1, lcm)}
            for r in range(1, L):
                w1 = (IDX['A'],) * r + (IDX['C'],) * (L - r)
                w2 = (IDX['C'],) * r + (IDX['A'],) * (L - r)
                expected[w1] = expected.get(w1, Fraction(0)) + Fraction(-2, lcm)
                expected[w2] = expected.get(w2, Fraction(0)) + Fraction(-2, lcm)
            keys = set(pS) | set(pg) | set(expected)
            for k in keys:
                got = pS.get(k, Fraction(0)) - pg.get(k, Fraction(0))
                exp = expected.get(k, Fraction(0))
                checks += check(f"D formula B={B} L={L}", got == exp)
            tv = sum(abs(pS.get(k, Fraction(0)) - pg.get(k, Fraction(0))) for k in keys) / 2
            checks += check(f"TV B={B} L={L}", tv == Fraction(4 * L - 4, lcm))
            # support size sanity
            checks += check(f"support size B={B} L={L}", len(keys) == 2 + 2 * (L - 1))
    return checks


def check_clean_asymptotic():
    checks = 0
    # (L-1)/B^3 asymptotic
    for L in [3, 5, 8]:
        vals = []
        target = (L - 1) / L
        for B in [200, 400, 800, 1600, 3200, 6400]:
            if L > B // 2 - 2:
                continue
            db, _ = clean_DB_two_block(L, B)
            vals.append(db * (B ** 3) / L)
        checks += check(f"asymptotic close L={L}", abs(vals[-1] - target) < 0.02)
        checks += check(f"asymptotic monotone-to-target L={L}", abs(vals[-1] - target) <= abs(vals[0] - target) + 1e-12)
    # explicit values mentioned in note
    db, _ = clean_DB_two_block(10, 10**6)
    ratio = db * ((10**6) ** 3) / 10
    checks += check("L=10 B=10^6 ratio ~0.9", abs(ratio - 0.9) < 0.001)
    # clean above near-twin factor
    checks += check("clean above near-twin factor", ((10 - 1) / 10) / KAPPA > 2.8e8)
    return checks


def check_noisy_instances():
    checks = 0
    rows = []
    for L in [2, 3, 4, 5, 6]:
        for B in range(max(2 * L + 4, L + 4), max(2 * L + 4, L + 4) + 12, 2):
            p = B // 2
            qlen = B // 2 - 1
            if p < L or qlen < L:
                continue
            S, g = make_two_block(B)
            pS = window_law(S, L)
            pg = window_law(g, L)
            qS = noisy_read_law(S, L)
            qg = noisy_read_law(g, L)
            db, bc = D_B(qS, qg)
            db_clean, _ = clean_DB_two_block(L, B)
            tv = TV(qS, qg)
            mS = acount_marginal(qS, L)
            mg = acount_marginal(qg, L)
            tv_a = 0.5 * sum(abs(mS[i] - mg[i]) for i in range(L + 1))
            db_a_lower = 0.5 * tv_a * tv_a
            lcm = len(S) * len(g)
            thr = KAPPA * L / (B ** 3)
            # sanity
            checks += check(f"BC in (0,1) B={B} L={L}", 0.0 < bc < 1.0)
            checks += check(f"DB positive B={B} L={L}", db > 0.0)
            checks += check(f"DP B={B} L={L}", db <= db_clean + 1e-9)
            checks += check(f"A-count lower B={B} L={L}", db + 1e-9 >= db_a_lower)
            # the actual claim
            checks += check(f"not near-twin B={B} L={L}", db > thr)
            rows.append((L, B, db, db_clean, thr, db / thr))
    checks += check("row count 30", len(rows) == 30)
    min_ratio = min(r[5] for r in rows)
    checks += check("min ratio >= 1.89e8", min_ratio >= 1.89e8)
    # spot-check a few table values from the note (rounded)
    table = {
        (2, 8): (7.211158e-03, 8.892663e-03, 1.235509e-11, 5.837e+08),
        (2, 10): (2.360788e-03, 2.985657e-03, 6.325804e-12, 3.732e+08),
        (2, 12): (1.053461e-03, 1.371490e-03, 3.660766e-12, 2.878e+08),
        (3, 10): (7.852852e-03, 9.309709e-03, 9.488706e-12, 8.276e+08),
        (3, 12): (3.065040e-03, 3.653245e-03, 5.491150e-12, 5.582e+08),
        (3, 16): (8.717351e-04, 1.066041e-03, 2.316579e-12, 3.763e+08),
    }
    by_key = {(L, B): r for (L, B, *r) in rows}
    for (L, B), (db_e, dbc_e, thr_e, ratio_e) in table.items():
        db, dbc, thr, ratio = by_key[(L, B)]
        checks += check(f"table db B={B} L={L}", abs(db - db_e) / db_e < 1e-4)
        checks += check(f"table dbc B={B} L={L}", abs(dbc - dbc_e) / dbc_e < 1e-4)
        checks += check(f"table thr B={B} L={L}", abs(thr - thr_e) / thr_e < 1e-4)
        checks += check(f"table ratio B={B} L={L}", abs(ratio - ratio_e) / ratio_e < 5e-3)
    return checks, rows


def check_scope_note_text():
    # Audit reads the note from the audited commit via git show in the caller's environment.
    # This function is a placeholder when run standalone from the worktree root after the
    # audit note is created; the actual scope/overclaim checks are in the audit note.
    return 0


def mutation():
    # Wrong claim: some tested instance is a near-twin.
    L, B = 2, 18
    S, g = make_two_block(B)
    qS = noisy_read_law(S, L)
    qg = noisy_read_law(g, L)
    db, _ = D_B(qS, qg)
    thr = KAPPA * L / (B ** 3)
    assert db < thr, "mutation: would be a near-twin (should not hold)"


def main():
    if MUTATE:
        try:
            mutation()
        except AssertionError:
            print("MUTATION FAIL")
            return 1
        print("MUTATION UNCAUGHT")
        return 2
    checks = 0
    checks += check_constants()
    checks += check_d_formula()
    checks += check_clean_asymptotic()
    noisy_checks, rows = check_noisy_instances()
    checks += noisy_checks
    print(f"OK: {checks} checks passed")
    print(f"noisy rows: {len(rows)}")
    print(f"min ratio: {min(r[5] for r in rows):.6e}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
