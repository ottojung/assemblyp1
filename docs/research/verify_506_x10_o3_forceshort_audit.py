#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-forceshort-506.md.

#506 milestone 2, exactly eps = 1/20.  Written from scratch by the auditor; no
code is shared with the packet verifier verify_506_x10_o3_forceshort.py.

Engine.  The packet evaluates popcounts of rotated bit masks.  Here every
defect D_s, every limit form L_s(q,rho,k) and every cut_t is an exact
quadratic form over the binary variables p_0..p_{q-1}, stored as a dictionary
mapping a sorted monomial tuple to an integer coefficient.  Forms are built
from the definitional index maps of the c = 2 normal form
(S = w + v + z, T = w + w, z = rot_k(P)) by expanding
n_11(W,s) = sum_i W_i W_{i+s}.  Identity checks compare whole forms, which is
stronger than the packet's basis-point checks; the packet's basis-point
coordinate counts are reproduced as well.  The exact S0 search evaluates a
form on the whole cube by a Gray-code walk maintaining the value and the
per-variable cross sums, and intersects the zero sets of L_1, L_2, ... over
the primitive words.

The blocks parallel the packet's, but each is re-derived:
  A  degree-2 third differences and basis/full-cube agreement of ID-CUT;
  B  ID-CUT L_{q+rho}(q,rho,t) = -cut_t, as forms and at every basis point;
  C  Lemma PERIOD L_{s+q} = L_s for s >= t, its sharpness, q <= 12 (deep 14);
  D  the exact least S0(q,rho,t), maxima, digest, argmax, q <= 10 (deep 11);
  E  the range arithmetic of the conditional short-end closure, q <= 200;
  F  the exact obstructions and witnesses;
  G  the two definitional d = q instances and Theorem REFL;
  R0 the rho = 0 circulant identity L_s = -sum_c e_c e_{c+s} (E-RHO0) and its
     immediate q-periodicity;
  X  a definitional cross-check of the form engine against a naive pair count;
  M  --mutate: wrong variants of this verifier's own checks, each of which
     must be rejected;
  P  --packet-mutations: semantic mutations of the packet verifier on
     temporary copies (the committed packet file is never modified).

Every count is asserted against PINS.  Every block failure is fatal:
`check` raises CheckError and `main` returns nonzero unless every block passes.
Standard library only, exact integers, no randomness, no floating point in any
decision.
"""

import importlib.util
import itertools
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKET = HERE / "verify_506_x10_o3_forceshort.py"


class CheckError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


# --------------------------------------------------------------- quadratic forms

def fadd(f, g, sign=1):
    """f + sign*g, canonical (zero coefficients dropped)."""
    out = dict(f)
    for mono, c in g.items():
        v = out.get(mono, 0) + sign * c
        if v:
            out[mono] = v
        else:
            out.pop(mono, None)
    return out


def feval(f, p):
    total = 0
    for mono, c in f.items():
        term = c
        for i in mono:
            term *= p[i]
        total += term
    return total


def monomial(a, b):
    if a == b:
        return (a,)
    return (a, b) if a < b else (b, a)


# ------------------------------------------------------------- c = 2 normal form

def normal_form_indices(q, d, G, k):
    """Index maps of S = w + v + z and T = w + w into p_0..p_{q-1}, and n = 2m."""
    m = G + d
    w = [i % q for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(i + k) % G] for i in range(G)]
    S = w + v + z
    T = w + w
    return S, T, 2 * m


def pair_form(idx, s, n):
    """The quadratic form sum_i p_{idx[i]} p_{idx[(i+s) mod n]}."""
    f = {}
    for i in range(n):
        mono = monomial(idx[i], idx[(i + s) % n])
        f[mono] = f.get(mono, 0) + 1
    return f


def defect_forms(Sidx, Tidx, n, smax):
    """D_s for s = 0..smax as exact quadratic forms."""
    return [fadd(pair_form(Sidx, s, n), pair_form(Tidx, s, n), -1)
            for s in range(smax + 1)]


def least_G(q, rho, smax, k):
    G = rho
    while G < smax + q + k:
        G += q
    return G


def limit_forms(q, rho, k, smax):
    """L_s(q,rho,k), s = 1..smax, as forms, at the least admissible G."""
    check(q >= 2, "q >= 2")
    check(k >= 1, "k >= 1")
    check(0 <= rho < q, "rho in [0,q)")
    G = least_G(q, rho, smax, k)
    Sidx, Tidx, n = normal_form_indices(q, q, G, k)
    D = defect_forms(Sidx, Tidx, n, smax + q)
    return [fadd(D[s + q], D[s], -1) for s in range(1, smax + 1)], G


def cut_form(q, t):
    """sum_c (p_c - p_{c+t})^2 as a form, reduced modulo p_i^2 - p_i."""
    f = {}
    for c in range(q):
        a, b = c, (c + t) % q
        f[(a,)] = f.get((a,), 0) + 1
        f[(b,)] = f.get((b,), 0) + 1
        if a != b:
            mono = monomial(a, b)
            f[mono] = f.get(mono, 0) - 2
        else:
            f[(a,)] = f.get((a,), 0) - 2
    return {mono: c for mono, c in f.items() if c}


# ------------------------------------------------------------------------ words

def words(q):
    return [tuple((w >> i) & 1 for i in range(q)) for w in range(1 << q)]


def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q


def basis_points(q):
    pts = [(0,) * q]
    for i in range(q):
        v = [0] * q
        v[i] = 1
        pts.append(tuple(v))
    for i in range(q):
        for j in range(i + 1, q):
            v = [0] * q
            v[i] = v[j] = 1
            pts.append(tuple(v))
    return pts


def n11_naive(W, s):
    n = len(W)
    return sum(W[i] * W[(i + s) % n] for i in range(n))


# ------------------------------------------------------------- Gray-code zero set

def primitive_mask(q):
    mask = 0
    for step in range(1 << q):
        w = step ^ (step >> 1)
        p = tuple((w >> i) & 1 for i in range(q))
        if minperiod(p) == q:
            mask |= 1 << step
    return mask


def zero_mask(f, q, prim_mask):
    """Bit mask (over Gray steps) of the primitive points where f = 0."""
    N = 1 << q
    lin = [0] * q
    adj = [[] for _ in range(q)]
    const = 0
    for mono, c in f.items():
        if len(mono) == 0:
            const += c
        elif len(mono) == 1:
            lin[mono[0]] += c
        else:
            i, j = mono
            adj[i].append((j, c))
            adj[j].append((i, c))
    cross = [0] * q
    p = [0] * q
    val = const
    zero = 0
    if val == 0 and (prim_mask & 1):
        zero |= 1
    for step in range(1, N):
        a = (step & -step).bit_length() - 1
        delta = lin[a] + cross[a]
        if p[a] == 0:
            p[a] = 1
            val += delta
            for b, c in adj[a]:
                cross[b] += c
        else:
            p[a] = 0
            val -= delta
            for b, c in adj[a]:
                cross[b] -= c
        if val == 0 and ((prim_mask >> step) & 1):
            zero |= 1 << step
    return zero


def s0_exact(q, rho, k, cap):
    """Least S with no primitive common zero of L_1..L_S, or None above cap."""
    forms, _ = limit_forms(q, rho, k, cap)
    prim = primitive_mask(q)
    alive = prim
    for s, f in enumerate(forms, 1):
        alive &= zero_mask(f, q, prim)
        if alive == 0:
            return s
    return None


# ---------------------------------------------------------------------- Block A

def block_A(qmax_full=8, qmax_deg=6):
    cases = 0
    agree = 0
    checks = 0
    for q in range(2, qmax_full + 1):
        full = words(q)
        basis = basis_points(q)
        for rho in range(q):
            for t in range(1, q):
                cols, _ = limit_forms(q, rho, t, q + rho)
                cut = cut_form(q, t)
                diff = [fadd(cols[q + rho - 1], cut)]
                check(all(feval(diff[0], p) == 0 for p in full),
                      "ID-CUT fails on the full cube (q=%d rho=%d t=%d)" % (q, rho, t))
                check(all(feval(diff[0], p) == 0 for p in basis), "basis ID-CUT")
                check(all(feval(diff[0], p) == 0 for p in full)
                      == all(feval(diff[0], p) == 0 for p in basis),
                      "basis and full cube disagree")
                agree += 1
                cases += 1
                checks += len(full) + len(basis)
                if q <= qmax_deg:
                    cols_s, _ = limit_forms(q, rho, t, 3 * q)
                    for s in range(3 * q):
                        for i, j, l in itertools.combinations(range(q), 3):
                            tot = 0
                            for bits in itertools.product((0, 1), repeat=3):
                                v = [0] * q
                                for b, x in zip(bits, (i, j, l)):
                                    v[x] = b
                                sign = 1 if sum(bits) % 2 == 0 else -1
                                tot += sign * feval(cols_s[s], v)
                            check(tot == 0, "L_s has a degree-3 term")
                            checks += 1
                    for i, j, l in itertools.combinations(range(q), 3):
                        tot = 0
                        for bits in itertools.product((0, 1), repeat=3):
                            v = [0] * q
                            for b, x in zip(bits, (i, j, l)):
                                v[x] = b
                            sign = 1 if sum(bits) % 2 == 0 else -1
                            tot += sign * feval(cut, v)
                        check(tot == 0, "cut_t has a degree-3 term")
                        checks += 1
    return dict(cases=cases, agree=agree, checks=checks)


# ---------------------------------------------------------------------- Block B

def block_B(qmax=20):
    cases = 0
    coords = 0
    form_equal = 0
    for q in range(2, qmax + 1):
        pts = basis_points(q)
        for rho in range(q):
            for t in range(1, q):
                cols, _ = limit_forms(q, rho, t, q + rho)
                cut = cut_form(q, t)
                lhs = cols[q + rho - 1]
                neg_cut = {mono: -c for mono, c in cut.items()}
                if lhs == neg_cut:
                    form_equal += 1
                for p in pts:
                    check(feval(lhs, p) == -feval(cut, p),
                          "ID-CUT fails at q=%d rho=%d t=%d p=%r" % (q, rho, t, p))
                    coords += 1
                cases += 1
    return dict(cases=cases, coords=coords, form_equal=form_equal,
                points=coords)


# ---------------------------------------------------------------------- Block C

def block_C(qmax=12, smax_mult=4):
    good = 0
    bad = 0
    bad_pairs = 0
    sharp = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            witnesses = 0
            for rho in range(q):
                cols, _ = limit_forms(q, rho, t, smax_mult * q + q)
                for s in range(1, smax_mult * q + 1):
                    same = cols[s - 1] == cols[s + q - 1]
                    if s >= t:
                        check(same, "periodicity fails at q=%d rho=%d t=%d s=%d"
                              % (q, rho, t, s))
                        good += 1
                    elif not same:
                        bad += 1
                        bad_pairs += 1
            if t >= 2:
                for rho in range(q):
                    cols, _ = limit_forms(q, rho, t, t + q)
                    if cols[t - 2] != cols[t - 2 + q]:
                        witnesses += 1
                check(witnesses >= 1, "no sharpness witness at q=%d t=%d" % (q, t))
                sharp += 1
    return dict(good=good, bad=bad, bad_pairs=bad_pairs, sharp=sharp)


# ---------------------------------------------------------------------- Block D

S0_MAX = {2: 1, 3: 2, 4: 3, 5: 5, 6: 5, 7: 9, 8: 9, 9: 13, 10: 13, 11: 17}


def block_D(qmax=10, cap_mult=6):
    values = {}
    counts = 0
    argmax = {}
    digest = {}
    for q in range(2, qmax + 1):
        mx = 0
        dig = 0
        best = None
        for rho in range(q):
            for t in range(1, q):
                v = s0_exact(q, rho, t, cap_mult * q)
                check(v is not None, "S0 above the cap at q=%d rho=%d t=%d" % (q, rho, t))
                check(v <= q + t - 1,
                      "S0 > q+t-1 at q=%d rho=%d t=%d: %d" % (q, rho, t, v))
                if q <= 6:
                    # cross-check the Gray-code search against a plain scan
                    all_forms, _ = limit_forms(q, rho, t, cap_mult * q)
                    prims = [p for p in words(q) if minperiod(p) == q]
                    brute = None
                    for S in range(1, cap_mult * q + 1):
                        if all(any(feval(all_forms[s - 1], p) != 0
                                   for s in range(1, S + 1)) for p in prims):
                            brute = S
                            break
                    check(brute == v, "Gray search disagrees at q=%d rho=%d t=%d"
                          % (q, rho, t))
                values[(q, rho, t)] = v
                if v > mx:
                    mx = v
                    best = (rho, t)
                dig = (dig * 1000003 + v) % (1 << 61)
                counts += 1
        check(mx == S0_MAX[q], "S0 maximum at q=%d is %d, pinned %d" % (q, mx, S0_MAX[q]))
        digest[q] = dig
        argmax[q] = best
    return dict(counts=counts,
                maxima=tuple(S0_MAX[q] for q in range(2, qmax + 1)),
                digest=tuple(digest[q] for q in range(2, qmax + 1)),
                argmax=tuple(argmax[q] for q in range(2, qmax + 1)),
                values=values)


# ---------------------------------------------------------------------- Block E

def block_E(qmax=200):
    checks = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            S0 = q + t - 1
            for G in range(5 * q + 1, 12 * q + 1):
                m = G + q
                Lmin = (5 * m) // 6 + 1
                check(Lmin <= G, "no admissible L")
                check(S0 <= Lmin - q - 1, "S0 does not fit the E-system range")
                check(G >= S0 + q + t, "G does not reach S0+q+t")
                checks += 1
    q, t, G = 8, 7, 5 * 8 + 1
    check(not (G >= 4 * q + q + t), "the 4q witness")
    check(G >= (q + t - 1) + q + t, "the q+t-1 bound fits where 4q does not")
    m = G + q
    Lmin = (5 * m) // 6 + 1
    check(q + t - 1 <= Lmin - q - 1, "the q+t-1 bound in the E range")
    return dict(checks=checks)


# ---------------------------------------------------------------------- Block F

def block_F():
    q, rho, k, p = 4, 2, 1, (0, 0, 1, 1)
    forms, _ = limit_forms(q, rho, k, 1)
    check(feval(forms[0], p) == 0, "the LIMIT-FORCE(1) witness")
    sets = 0
    for q in range(2, 31):
        for G in range(5 * q + 1, 8 * q + 1):
            lhs = {k for k in range(1, G) if 1 <= G - k <= q - 1 and k % q != 0}
            rhs = {k for k in range(G - q + 1, G) if k % q != 0}
            check(lhs == rhs, "remainder set form")
            check((G - (G - q)) % q == 0, "k = G-q is an orbit")
            check(G - q not in lhs, "k = G-q is not in the remainder")
            sets += 1
    fails = 0
    for q in range(2, 101):
        for t in range(1, q):
            check(not (q >= q + t), "TAIL-CUT condition")
            check(not (t <= q - q), "BRIDGE condition")
            fails += 1
    check(s0_exact(8, 4, 21, 4 * 8) == 4, "S0(8,4,21)")
    check(s0_exact(8, 5, 21, 4 * 8) == 20, "S0(8,5,21)")
    return dict(sets=sets, fails=fails)


# ---------------------------------------------------------------------- Block G

def block_G():
    zero_pins = []
    refl = 0
    for (q, G, L, t) in ((4, 21, 21, 3), (6, 32, 32, 5)):
        rho = G % q
        k = G - t
        check(L <= G and 5 * (G + q) < 6 * L, "admissible")
        check(k % q != 0 and t % q != 0, "non-orbit")
        Sidx, Tidx, n = normal_form_indices(q, q, G, k)
        D = defect_forms(Sidx, Tidx, n, L - 1 + q)
        Z = []
        maxper = 0
        for p in words(q):
            if all(feval(fadd(D[s + q], D[s], -1), p) == 0
                   for s in range(1, L - q)):
                Z.append(p)
                maxper = max(maxper, minperiod(p))
        check(maxper < q, "primitive E-zero at the pinned instance")
        zero_pins.append((q, G, L, t, len(Z), maxper))
        def reflect(p):
            return tuple(p[(rho - 1 - j) % q] for j in range(q))
        Dk = defect_forms(Sidx, Tidx, n, 2 * (G + q))
        Sidx2, Tidx2, n2 = normal_form_indices(q, q, G, G - k)
        Dg = defect_forms(Sidx2, Tidx2, n2, 2 * (G + q))
        check(n == n2, "same circle")
        for p in words(q):
            p2 = reflect(p)
            check(all(feval(Dk[s], p) == feval(Dg[s], p2)
                      for s in range(2 * (G + q) + 1)), "REFL")
            refl += 1
    return dict(zeros=tuple(zero_pins), refl=refl)


# ----------------------------------------------------------------- Block R0

def block_R0(qmax=8, smax_mult=4):
    """rho = 0: L_s = -sum_c e_c e_{c+s} (E-RHO0) and L_{s+q} = L_s for s >= 1."""
    cases = 0
    periods = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            forms, _ = limit_forms(q, 0, t, smax_mult * q + q)
            e = [fadd({((c + t) % q,): 1}, {(c,): -1}) for c in range(q)]
            for s in range(1, smax_mult * q + 1):
                rhs = {}
                for c in range(q):
                    rhs = fadd(rhs, fprod(e[c], e[(c + s) % q]), -1)
                check(forms[s - 1] == rhs,
                      "E-RHO0 form at q=%d t=%d s=%d" % (q, t, s))
                cases += 1
                check(forms[s - 1] == forms[s + q - 1],
                      "rho=0 periodicity at q=%d t=%d s=%d" % (q, t, s))
                periods += 1
    return dict(cases=cases, periods=periods)


def fprod(f, g):
    """Product of two forms in the quotient ring R[p]/(p_i^2 - p_i)."""
    out = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            mono = tuple(sorted(set(m1 + m2)))
            out[mono] = out.get(mono, 0) + c1 * c2
    return {mono: c for mono, c in out.items() if c}


# ---------------------------------------------------------------------- Block X

def block_X():
    """Cross-check the form engine against a naive definitional pair count."""
    checks = 0
    for q in range(2, 5):
        for d in (q, 2 * q):
            for G in range(q + 1, 4 * q):
                for k in (1, G // 2, G - 1):
                    if not (1 <= k < G):
                        continue
                    Sidx, Tidx, n = normal_form_indices(q, d, G, k)
                    D = defect_forms(Sidx, Tidx, n, 2 * q)
                    for p in words(q):
                        S = [p[i] for i in Sidx]
                        T = [p[i] for i in Tidx]
                        for s in range(1, 2 * q + 1):
                            check(feval(D[s], p) == n11_naive(S, s) - n11_naive(T, s),
                                  "form engine disagrees with the pair count")
                            checks += 1
    return dict(checks=checks)


# ---------------------------------------------------------------------- Block H

def block_H():
    """The proposed obstruction instance of the note is in fact decided.

    (q,d,G,L,k) = (13,13,66,66,60) is admissible and non-orbit with
    t = G-k = 6; the exact S0(13,1,6) = 1 <= q+t-1, so Corollary SHORT-CLOSE
    applies (R-O3FS-3)."""
    q, d, G, L, k = 13, 13, 66, 66, 60
    t = G - k
    check(1 <= t < q, "remainder")
    check(G > 5 * q, "G > 5q")
    check(L <= G and 5 * (G + d) < 6 * L, "admissible")
    check(k % q != 0 and t % q != 0 and (G - t) % q != 0, "non-orbit")
    v = s0_exact(q, G % q, t, 6 * q)
    check(v == 1, "S0(13,1,6) = 1")
    check(v <= q + t - 1, "SHORT-CLOSE bound")
    check(4 * q <= L - q - 1, "E-system range")
    check(G >= v + q + t, "G condition")
    return dict(s0=v, q=q, t=t)



# ------------------------------------------------------------------- self mutations

def mutations():
    """Wrong variants of this verifier's own checks; each must raise."""
    caught = []

    def expect(name, fn):
        try:
            fn()
        except CheckError:
            caught.append(name)
            return
        raise CheckError("mutation not caught: " + name)

    q, rho, t = 5, 2, 3
    forms, _ = limit_forms(q, rho, t, 3 * q)
    cut = cut_form(q, t)
    pts = basis_points(q)

    def m1():
        check(all(feval(forms[q - 1], p) == -feval(cut, p) for p in pts),
              "ID-CUT at s=q")
    expect("ID-CUT at s=q", m1)

    def m2():
        cut2 = cut_form(q, t + 1)
        check(all(feval(forms[q + rho - 1], p) == -feval(cut2, p) for p in pts),
              "ID-CUT against cut_{t+1}")
    expect("ID-CUT against cut_{t+1}", m2)

    def m3():
        forms3, _ = limit_forms(q, rho, t + 1, q + rho)
        check(all(feval(forms3[q + rho - 1], p) == -feval(cut, p) for p in pts),
              "ID-CUT at k+1")
    expect("ID-CUT at k+1", m3)

    def m4():
        bad_rho = None
        for rr in range(q):
            forms4, _ = limit_forms(q, rr, t, t + q)
            if forms4[t - 2] != forms4[t - 2 + q]:
                bad_rho = rr
                break
        check(bad_rho is not None, "no non-periodic rho at s=t-1")
        forms4, _ = limit_forms(q, bad_rho, t, t + q)
        check(forms4[t - 2] == forms4[t - 2 + q], "periodicity at s=t-1")
    expect("periodicity at s=t-1", m4)

    def m5():
        forms5, _ = limit_forms(q, rho, t, t + q)
        check(forms5[t - 1] == forms5[t + q - 2], "period q-1")
    expect("period q-1", m5)

    def m6():
        # dropping the primitive filter makes the constant words permanent zeros
        forms6, _ = limit_forms(4, 1, 1, 4 * 4)
        alive = (1 << 16) - 1
        for f in forms6:
            alive &= zero_mask(f, 4, (1 << 16) - 1)
        check(alive == 0, "primitive filter dropped")
    expect("primitive filter dropped", m6)

    def m7():
        check(s0_exact(8, 2, 5, 9) <= 5, "S0 <= t")
    expect("S0 <= t", m7)

    def m8():
        witness, _ = limit_forms(4, 2, 1, 1)
        check(feval(witness[0], (0, 0, 1, 1)) != 0, "LIMIT-FORCE(1)")
    expect("LIMIT-FORCE(1) at the witness", m8)

    def m9():
        qq, G = 3, 22
        lhs = {k for k in range(1, G) if 1 <= G - k <= qq - 1}
        rhs = {k for k in range(G - qq + 1, G) if k % qq != 0}
        check(lhs == rhs, "remainder without q not dividing k")
    expect("remainder without q not dividing k", m9)

    def m10():
        check(s0_exact(8, 4, 21, 4 * 8) == 5, "S0(8,4,21)=5")
    expect("S0(8,4,21) = 5", m10)

    def m11():
        qq, G, kk = 4, 21, 3
        rho_ = G % qq
        Sidx, Tidx, n = normal_form_indices(qq, qq, G, kk)
        Sidx2, Tidx2, n2 = normal_form_indices(qq, qq, G, G - kk)
        Dk = defect_forms(Sidx, Tidx, n, 2 * (G + qq))
        Dg = defect_forms(Sidx2, Tidx2, n2, 2 * (G + qq))
        def wrong(p):
            return tuple(p[(rho_ - j) % qq] for j in range(qq))
        check(all(all(feval(Dk[s], p) == feval(Dg[s], wrong(p))
                      for s in range(2 * (G + qq) + 1)) for p in words(qq)),
              "REFL offset rho")
    expect("REFL offset rho", m11)

    def m12():
        qq, t_, G = 2, 1, 5 * 2
        m_ = G + qq
        Lmin = (5 * m_) // 6 + 1
        check(Lmin <= G, "G = 5q range")
    expect("G = 5q range", m12)

    check(len(caught) == 12, "self mutations: %d caught" % len(caught))
    return tuple(caught)


# ------------------------------------------------------------ packet mutations

def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def packet_mutations():
    """Semantic mutations of the packet verifier on temporary copies."""
    src = PACKET.read_text()
    runners = {
        "B6": lambda m: m.block_B(6),
        "C6": lambda m: m.block_C(6),
        "D5": lambda m: m.block_D(5),
        "G": lambda m: m.block_G(),
        "F": lambda m: m.block_F(),
        "A": lambda m: m.block_A(6, 5),
        "Epin": lambda m: m.compare("E", m.block_E(), m.PINS["E"]),
    }
    muts = [
        ("ID-CUT sign flipped",
         "check(cols[i][q + rho - 1] == -cut[i],",
         "check(cols[i][q + rho - 1] == cut[i],", "B6"),
        ("ID-CUT at s=q",
         "check(cols[i][q + rho - 1] == -cut[i],",
         "check(cols[i][q - 1] == -cut[i],", "B6"),
        ("ID-CUT at k+1",
         "cols, _ = limit_columns(q, rho, t, q + rho, pts)",
         "cols, _ = limit_columns(q, rho, t + 1, q + rho, pts)", "B6"),
        ("T = w + reverse(w)",
         "T = w + w\n    return word_mask(S), word_mask(T), 2 * m",
         "T = w + w[::-1]\n    return word_mask(S), word_mask(T), 2 * m", "B6"),
        ("periodicity threshold s >= t+1",
         "if s >= t:", "if s >= t + 1:", "C6"),
        ("period q-1",
         "same = all(cols[i][s - 1] == cols[i][s + q - 1] for i in range(len(pts)))",
         "same = all(cols[i][s - 1] == cols[i][s + q - 2] for i in range(len(pts)))",
         "C6"),
        ("Block C s range shortened",
         "for s in range(1, smax_mult * q + 1):",
         "for s in range(1, smax_mult * q):", "C6"),
        ("primitive filter dropped",
         "prim = [i for i, p in enumerate(points) if minperiod(p) == q]",
         "prim = list(range(len(points)))", "D5"),
        ("S0 cap 6q -> 2q",
         "def block_D(qmax=10, cap_mult=6):",
         "def block_D(qmax=10, cap_mult=2):", "D5"),
        ("E G range from 5q+2",
         "for G in range(5 * q + 1, 12 * q + 1):",
         "for G in range(5 * q + 2, 12 * q + 1):", "Epin"),
        ("E G condition weakened",
         "check(G >= S0 + q + t, \"G does not reach S0+q+t\")",
         "check(G >= S0 + q, \"G does not reach S0+q+t\")", "Epin"),
        ("remainder set filter dropped",
         "rhs = {k for k in range(G - q + 1, G) if k % q != 0}",
         "rhs = {k for k in range(G - q + 1, G)}", "F"),
        ("E-system range shortened",
         "range(1, L - q)", "range(1, L - q - 1)", "G"),
        ("REFL offset rho-1 -> rho",
         "return tuple(p[(rho - 1 - j) % q] for j in range(q))",
         "return tuple(p[(rho - j) % q] for j in range(q))", "G"),
        ("degree-face s range shortened",
         "for s in range(3 * q):", "for s in range(3 * q - 1):", "A"),
        ("limit_G step q -> 2q (valid alternative)",
         "G += q", "G += 2 * q", "B6"),
    ]
    with tempfile.TemporaryDirectory() as td:
        base = load_module(PACKET, "pkt_base")
        baseline = {name: runners[name](base) for name in runners}
        results = []
        for idx, (name, old, new, runner) in enumerate(muts):
            check(src.count(old) == 1, "mutation %r: %d occurrences" % (name, src.count(old)))
            path = Path(td) / ("pkt_%02d.py" % idx)
            path.write_text(src.replace(old, new))
            mod = load_module(path, "pkt_%02d" % idx)
            try:
                got = runners[runner](mod)
            except Exception as err:  # CheckError, or any crash
                results.append((name, "caught", type(err).__name__))
                continue
            if got != baseline[runner]:
                results.append((name, "caught", "result changed"))
            else:
                results.append((name, "survived", "-"))
    expected_survivors = {
        "S0 cap 6q -> 2q",              # provably sufficient cap
        "E G condition weakened",      # weaker true check
        "E-system range shortened",    # weaker check, same pinned zeros
        "limit_G step q -> 2q (valid alternative)",  # L_s is G-free
    }
    survived = {name for name, outcome, _ in results if outcome == "survived"}
    check(survived == expected_survivors,
          "packet mutation survivors changed: %r" % sorted(survived))
    return tuple(results)


# ------------------------------------------------------------------------ pins

PINS = {
    "A": dict(cases=168, agree=168, checks=42256),
    "B": dict(cases=2660, coords=362558, form_equal=2660, points=362558),
    "C": dict(good=19591, bad=1925, bad_pairs=1925, sharp=55),
    "D": dict(counts=330,
              maxima=(1, 2, 3, 5, 5, 9, 9, 13, 13),
              digest=(1000004, 1786925001340973101, 798753324583956329,
                      1636777184971313889, 66714572044092148,
                      1889078477457543145, 818033785748080818,
                      1079810630150130203, 1900330722719714353),
              argmax=((0, 1), (2, 2), (3, 3), (1, 3), (5, 5), (3, 5),
                      (2, 5), (5, 7), (4, 7))),
    "E": dict(checks=18666200),
    "F": dict(sets=1392, fails=4950),
    "G": dict(zeros=((4, 21, 21, 3, 2, 1), (6, 32, 32, 5, 2, 1)), refl=80),
    "R0": dict(cases=672, periods=672),
    "X": dict(checks=11232),
    "H": dict(s0=1, q=13, t=6),
}

DEEP_PINS = {
    "B": dict(cases=3542, coords=577346, form_equal=3542, points=577346),
    "C": dict(good=35945, bad=3731, bad_pairs=3731, sharp=78),
    "D": dict(counts=440,
              maxima=(1, 2, 3, 5, 5, 9, 9, 13, 13, 17),
              digest=(1000004, 1786925001340973101, 798753324583956329,
                      1636777184971313889, 66714572044092148,
                      1889078477457543145, 818033785748080818,
                      1079810630150130203, 1900330722719714353,
                      210269164122821710),
              argmax=((0, 1), (2, 2), (3, 3), (1, 3), (5, 5), (3, 5),
                      (2, 5), (5, 7), (4, 7), (7, 9))),
}


def compare(name, got, pinned):
    for key, val in pinned.items():
        check(got[key] == val, "%s.%s: %r != pinned %r" % (name, key, got[key], val))


def run(deep):
    out = {}
    out["A"] = block_A()
    out["B"] = block_B(22 if deep else 20)
    out["C"] = block_C(14 if deep else 12)
    out["D"] = block_D(11 if deep else 10)
    out["E"] = block_E()
    out["F"] = block_F()
    out["G"] = block_G()
    out["R0"] = block_R0()
    out["X"] = block_X()
    out["H"] = block_H()
    return out


def main(argv):
    modes = {"--deep", "--mutate", "--packet-mutations"}
    for arg in argv:
        check(arg in modes, "unknown argument: " + arg)
    if "--mutate" in argv:
        caught = mutations()
        print("self mutations: %d/%d caught" % (len(caught), len(caught)))
        print("OK")
        return 0
    if "--packet-mutations" in argv:
        results = packet_mutations()
        for name, outcome, why in results:
            print("%-45s %-9s %s" % (name, outcome, why))
        caught = sum(1 for _, outcome, _ in results if outcome == "caught")
        print("packet mutations: %d/%d caught" % (caught, len(results)))
        print("OK")
        return 0
    deep = "--deep" in argv
    res = run(deep)
    for name in ("A", "B", "C", "D", "E", "F", "G", "R0", "X", "H"):
        pins = DEEP_PINS[name] if deep and name in DEEP_PINS else PINS[name]
        compare(name, res[name], pins)
    for name in ("A", "B", "C", "D", "E", "F", "G", "R0", "X", "H"):
        pins = DEEP_PINS[name] if deep and name in DEEP_PINS else PINS[name]
        summary = {k: v for k, v in res[name].items() if k in pins}
        print(name, summary)
    print("OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except CheckError as err:
        print("FAIL: %s" % err)
        sys.exit(1)
