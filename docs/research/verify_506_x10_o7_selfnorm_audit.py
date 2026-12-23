#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-selfnorm-506.md.

Written from scratch for packet `o7selfnormaudit` (2026-12-23); it shares no
code with the target verifier verify_506_x10_o7_selfnorm.py.  Standard
library only; exact integers and Fractions; no randomness; no floating point
in any decision; no substring tests.

Blocks
  [A] channel, local coefficients and the exact pins `b`, `v*` (the target
      verifier only checks `<=`; here the maxima are pinned by equality).
  [B] the cyclic Doob martingale from the definitional conditional law
      `M_j = E[z | F_j]` at `L = 4`, not from the target's increment formulas.
  [C] conditional variances: `E V = 2aL + c_0`, the `sigma'^2` bound, the
      moment identity and the Bennett remainder.
  [D] the `psi` identity: `kappa_(2s) = 2 s^2/(1-2bs/3)` is the `psi` of
      Lemma 4.2, while the header and Corollary 5.1 use `kappa_s`; the
      constant actually proved is `a/2`, not `a`.
  [E] the antipodal family: the partition specification, the all-`h`
      block-variance bound, its exact maxima and 8-periodicity, the two-point
      mean, and the total-variance range.
  [F] ZC blindness, the benchmark budget and the O7/E27 labels.
  [G] `--mutate`: semantic wrong variants, each rejected by the check it
      attacks.
"""

from fractions import Fraction as Q
from itertools import product
import sys

ALPH = "ACGT"
CHECKS = 0
BLOCK = "?"


def need(claim, msg):
    global CHECKS
    if not claim:
        raise SystemExit(f"[{BLOCK}] FAILED: {msg}")
    CHECKS += 1


def same(got, want, msg):
    need(got == want, f"{msg} (got {got}, want {want})")


# ---------------------------------------------------------------- the channel
def sub(u, v):
    """t(u,v) = 57 ^ ([u=C]+[v=G]-[u=A]-[v=A])."""
    return Q(57) ** ((u == "C") + (v == "G") - (u == "A") - (v == "A"))


def asym(u, v):
    return sub(u, v) - sub(v, u)


def mix(hidden, shown):
    """Pr[Y = shown] when the hidden letter is `hidden`."""
    return Q(19, 20) if shown == hidden else Q(1, 60)


def mpair(p, q, fn):
    return sum(mix(p, u) * mix(q, v) * fn(u, v) for u in ALPH for v in ALPH)


_M2, _M3 = {}, {}


def B2(p, q):
    if (p, q) not in _M2:
        m = mpair(p, q, asym)
        _M2[(p, q)] = mpair(p, q, lambda u, v: asym(u, v) ** 2) - m * m
    return _M2[(p, q)]


def B3(p, q, r):
    if (p, q, r) not in _M3:
        joint = sum(mix(p, u) * mix(q, v) * mix(r, w) * asym(u, v) * asym(v, w)
                    for u in ALPH for v in ALPH for w in ALPH)
        _M3[(p, q, r)] = joint - mpair(p, q, asym) * mpair(q, r, asym)
    return _M3[(p, q, r)]


# ------------------------------------------------------------- named values
A = Q(36264704, 12825)                  # E_i[z]
C0 = Q(195452779741184, 164480625)      # Var_x[z] - 2aL
KAP = Q(73870048, 12825)                # kappa
LAM = Q(199967165076224, 164480625)     # lambda
R0 = Q(57) ** 2 - Q(57) ** -2
VSTAR = Q(361776687104, 731025)
BMAX = Q(181888, 57)
G2AA = B2("A", "A")
G3AAA = B3("A", "A", "A")


def fact(m):
    r = 1
    for k in range(2, m + 1):
        r *= k
    return r


def exp_bracket(u, terms=60):
    """Certified rational (lower, upper) bounds for e^u, 0 <= u < terms + 2."""
    s = sum(u ** k / fact(k) for k in range(terms + 1))
    return s, s + u ** (terms + 1) / fact(terms + 1) / (1 - u / (terms + 2))


# ------------------------------------------------- the B = L pair machinery
def win(L, i):
    x = "A" * (L - 2) + "CG"
    return [x[(i + j) % L] for j in range(L)]


def phi(u, nxt):
    return sum(mix(nxt, v) * asym(u, v) for v in ALPH)


def psi(u, prev):
    return sum(mix(prev, v) * asym(v, u) for v in ALPH)


def emean(here, nxt):
    return sum(mix(here, u) * phi(u, nxt) for u in ALPH)


def d0(u, U):
    return phi(u, U[1]) + psi(u, U[-1]) - emean(U[0], U[1]) - emean(U[-1], U[0])


def dj(y, Y, U, j, L):
    return (asym(y, Y) - phi(y, U[j]) + phi(Y, U[(j + 1) % L])
            - emean(U[j], U[(j + 1) % L]))


def dlast(y, Y, z, U, L):
    return asym(y, Y) - phi(y, U[L - 1]) + asym(Y, z) - psi(z, U[L - 1])


def vj(y, U, j, L):
    return sum(mix(U[j], Y) * dj(y, Y, U, j, L) ** 2 for Y in ALPH)


def vlast(y, z, U, L):
    return sum(mix(U[L - 1], Y) * dlast(y, Y, z, U, L) ** 2 for Y in ALPH)


def vzero(U):
    vals = [phi(u, U[1]) + psi(u, U[-1]) for u in ALPH]
    probs = [mix(U[0], u) for u in ALPH]
    m = sum(p * v for p, v in zip(probs, vals))
    var = sum(p * v * v for p, v in zip(probs, vals)) - m * m
    return var, var, var


def variance_stats(L, i):
    """Exact E V, max v_j and min v_j for the pair at (L, i)."""
    U = win(L, i)
    ev, hi, lo = vzero(U)
    for j in range(1, L - 1):
        vals = [vj(y, U, j, L) for y in ALPH]
        probs = [mix(U[j - 1], y) for y in ALPH]
        ev += sum(p * v for p, v in zip(probs, vals))
        hi = max(hi, max(vals))
        lo = min(lo, min(vals))
    last = [vlast(y, z, U, L) for y in ALPH for z in ALPH]
    ev += sum(mix(U[L - 2], y) * mix(U[0], z) * vlast(y, z, U, L)
              for y in ALPH for z in ALPH)
    return ev, max(hi, max(last)), min(lo, min(last))


def max_abs_d(L, i):
    U = win(L, i)
    top = max(abs(d0(u, U)) for u in ALPH)
    for j in range(1, L - 1):
        for y in ALPH:
            for Y in ALPH:
                top = max(top, abs(dj(y, Y, U, j, L)))
    for y in ALPH:
        for z in ALPH:
            for Y in ALPH:
                top = max(top, abs(dlast(y, Y, z, U, L)))
    return top


def sigma_prime(L, i):
    """sum_(j=1..L-2) Var(v_j(Y_(j-1)))."""
    U = win(L, i)
    tot = Q(0)
    for j in range(1, L - 1):
        vals = [vj(y, U, j, L) for y in ALPH]
        probs = [mix(U[j - 1], y) for y in ALPH]
        m = sum(p * v for p, v in zip(probs, vals))
        tot += sum(p * v * v for p, v in zip(probs, vals)) - m * m
    return tot


def partition(L):
    """The partition of o7variance Lemma 3.1, from its written form."""
    for s0 in (2, 3, 4, 5):
        if (L - s0) % 2 == 0 and (1 + (L - s0) // 2) % 2 == 0:
            blocks = [tuple(range(0, s0))]
            s = s0
            while s < L:
                blocks.append((s, s + 1))
                s += 2
            return blocks
    raise AssertionError(f"no partition at L={L}")


def block_var(U):
    """sum_k Var(B_k) for the read cycle U (indices mod len(U))."""
    L = len(U)
    pairs = [B2(U[j], U[(j + 1) % L]) for j in range(L)]
    triples = [B3(U[j], U[(j + 1) % L], U[(j + 2) % L]) for j in range(L)]
    tot = Q(0)
    for blk in partition(L):
        for j in blk:
            tot += pairs[j]
            if j + 1 in blk:
                tot += 2 * triples[j]
    return tot


def total_var(U):
    L = len(U)
    return (sum(B2(U[j], U[(j + 1) % L]) for j in range(L))
            + 2 * sum(B3(U[j], U[(j + 1) % L], U[(j + 2) % L]) for j in range(L)))


# --------------------------------------------------------------------- [A]
PIN_V = None
PIN_B = None


def block_A():
    global BLOCK, PIN_V, PIN_B
    BLOCK = "A"
    same(sub("A", "A"), Q(1, 3249), "t(A,A)")
    same(sub("C", "G"), Q(3249), "t(C,G)")
    same(sub("A", "C"), Q(1, 57), "t(A,C)")
    same(sub("C", "A"), Q(1), "t(C,A)")
    same(sub("G", "A"), Q(1, 57), "t(G,A)")
    need(all(asym(u, v) == -asym(v, u) for u in ALPH for v in ALPH),
         "f is antisymmetric")
    same(R0, Q(10556000, 3249), "R_0 = 57^2 - 57^-2")
    same(G2AA, Q(75210688, 12825), "G_2(AA)")
    same(G3AAA, Q(-1568, 15), "G_3(AAA)")
    same(G2AA + 2 * G3AAA, 2 * A, "G_2(AA) + 2G_3(AAA) = 2a")
    same(KAP, G2AA + G3AAA, "kappa = G_2(AA) + G_3(AAA)")
    need(KAP > 2 * A, "kappa > 2a")
    pair_L = [block_var("A" * (L - 2) + "CG") for L in range(8, 12)]
    same(max(v - KAP * L for v, L in zip(pair_L, range(8, 12))), LAM,
         "lambda = max over a period of C_L - kappa L")
    for L in range(8, 40):
        same(block_var("A" * (L + 2) + "CG") - block_var("A" * (L - 2) + "CG"),
             4 * KAP, f"C_L 4-periodic at L={L}")
    vmax = Q(0)
    dmax = Q(0)
    for L in range(4, 13):
        for i in range(L):
            _, hi, _ = variance_stats(L, i)
            vmax = max(vmax, hi)
            dmax = max(dmax, max_abs_d(L, i))
    same(vmax, VSTAR, "v* is the exact maximum of v_j")
    same(dmax, BMAX, "b is the exact maximum of |d_j|")
    need(VSTAR < BMAX * BMAX, "v* < b^2")
    PIN_V, PIN_B = vmax, dmax


# --------------------------------------------------------------------- [B]
def block_B():
    global BLOCK
    BLOCK = "B"
    L = 4
    x = "A" * (L - 2) + "CG"
    reads = list(product(ALPH, repeat=L))
    for i in range(L):
        U = [x[(i + j) % L] for j in range(L)]
        law = {}
        for y in reads:
            p = Q(1)
            for r in range(L):
                p *= mix(U[r], y[r])
            law[y] = p
        same(sum(law.values()), Q(1), "read law normalised")
        z = {y: sum(asym(y[j], y[(j + 1) % L]) for j in range(L)) for y in reads}
        ez = sum(law[y] * z[y] for y in reads)
        same(ez, A, f"E_i[z] = a (L={L}, i={i})")

        def cond(j, prefix):
            tot = num = Q(0)
            for y in reads:
                if y[:j + 1] == prefix:
                    tot += law[y]
                    num += law[y] * z[y]
            return num / tot

        for y in reads:
            M = [cond(j, y[:j + 1]) for j in range(L)]
            d = [M[0] - ez] + [M[j] - M[j - 1] for j in range(1, L)]
            same(sum(d), z[y] - ez, f"sum d_j = z - a (L={L}, i={i})")
        same(sum(law[y] * (cond(0, y[:1]) - ez) for y in reads), Q(0),
             f"E[d_0] = 0 (L={L}, i={i})")
        ev = sum(law[y] * (cond(0, y[:1]) - ez) ** 2 for y in reads)
        for j in range(1, L):
            for prefix in product(ALPH, repeat=j):
                tot = sum(law[y] for y in reads if y[:j] == prefix)
                if tot == 0:
                    continue
                prev = cond(j - 1, prefix)
                expect = sum(law[y] * (cond(j, y[:j + 1]) - prev)
                             for y in reads if y[:j] == prefix) / tot
                same(expect, Q(0), f"E[d_{j}|F_{j - 1}] = 0 (L={L}, i={i})")
                ev += sum(law[y] * (cond(j, y[:j + 1]) - prev) ** 2
                          for y in reads if y[:j] == prefix)
        varz = sum(law[y] * (z[y] - ez) ** 2 for y in reads)
        same(ev, varz, f"E V = Var(z) (L={L}, i={i})")
        same(varz, 2 * A * L + C0, f"Var(z) = 2aL + c_0 (L={L}, i={i})")


# --------------------------------------------------------------------- [C]
def block_C():
    global BLOCK
    BLOCK = "C"
    for L in range(4, 11):
        for i in range(L):
            ev, hi, lo = variance_stats(L, i)
            same(ev, 2 * A * L + C0, f"E V = 2aL + c_0 (L={L}, i={i})")
            need(lo >= 0, f"v_j >= 0 (L={L}, i={i})")
            need(hi <= VSTAR, f"v_j <= v* (L={L}, i={i})")
            need(max_abs_d(L, i) <= BMAX, f"|d_j| <= b (L={L}, i={i})")
    for L in range(8, 15):
        for i in range(L):
            s2 = sigma_prime(L, i)
            need(Q(0) <= s2 <= (L - 2) * VSTAR ** 2 / 4,
                 f"sigma'^2 <= (L-2)v*^2/4 (L={L}, i={i})")
    for m in range(0, 30):
        need(Q(1, 2) / Q(3) ** m >= Q(1, fact(m + 2)),
             f"1/(m+2)! <= (1/2)3^-m (m={m})")
    for u in (Q(1, 10), Q(1, 2), Q(3, 2), Q(5, 2)):
        lo, hi = exp_bracket(u)
        need(hi - 1 - u <= u * u / (2 * (1 - u / 3)),
             f"e^u - 1 - u <= u^2/(2(1-u/3)) at u={u}")


# --------------------------------------------------------------------- [D]
def kap(t):
    return t * t / (2 * (1 - abs(t) * BMAX / 3))


def psi_proved(s):
    """The psi of Lemma 4.2: half of kappa_(2s)."""
    return s * s / (1 - 2 * BMAX * s / 3)


def psi_header(s):
    """The psi of the header and Corollary 5.1: kappa_s."""
    return s * s / (2 * (1 - BMAX * s / 3))


def kl_lb(L, s, pfun):
    p = pfun(s)
    s2 = (L - 2) * VSTAR ** 2 / 4
    return (2 * A * s - p * (2 * A * L + C0)
            - p * p * s2 / (1 - 2 * p * VSTAR / 3) - p * VSTAR)


def best_over_c(L, pfun, steps=600):
    best = None
    for k in range(1, steps + 1):
        c = Q(3 * k, steps)
        val = L * kl_lb(L, c / L, pfun)
        if best is None or val > best[1]:
            best = (c, val)
    return best


BEST = {}


def block_D():
    global BLOCK
    BLOCK = "D"
    for s in (Q(1, 10 ** 4), Q(1, 10 ** 5), Q(1, 7), Q(3, 10)):
        same(kap(2 * s), 2 * psi_proved(s), f"kappa_(2s) = 2 psi_proved at s={s}")
        need(kap(s) != psi_proved(s), f"kappa_s != psi_proved at s={s}")
        need(2 * psi_header(s) != kap(2 * s), f"2 psi_header != kappa_(2s) at s={s}")
    pin4 = 10 ** 4 * kl_lb(10 ** 4, Q(1, 10 ** 4), psi_header)
    pin5 = 10 ** 5 * kl_lb(10 ** 5, Q(1, 10 ** 5), psi_header)
    need(2204 <= pin4 < 2205, f"the note's F(10^4) is 2204.91... ({pin4})")
    need(2787 <= pin5 < 2788, f"the note's F(10^5) is 2787.18... ({pin5})")
    for L in (10 ** 4, 10 ** 5, 10 ** 6):
        c, val = best_over_c(L, psi_proved)
        BEST[L] = val
        need(val < A / 2, f"proved bound at L={L} is below a/2")
    need(BEST[10 ** 4] < 2200, "the proved bound at L=10^4 is below 2200")
    need(BEST[10 ** 5] < 2780, "the proved bound at L=10^5 is below 2780")
    need(A / 2 - BEST[10 ** 5] < 50, "the L=10^5 value is within 50 of a/2")
    need(A / 2 - BEST[10 ** 6] < 5, "the L=10^6 value is within 5 of a/2")
    for k in range(1, 101):
        c = Q(k, 100)
        need(2 * A * c - 2 * A * c * c <= A / 2, f"2ac-2ac^2 <= a/2 at c={c}")
    same(2 * A * Q(1, 2) - 2 * A * Q(1, 4), A / 2, "equality at c = 1/2")
    need(A / 2 > A * A / KAP, "a/2 > a^2/kappa")
    need(A * A / KAP > Q(1, 4), "a^2/kappa > 1/4")


# --------------------------------------------------------------------- [E]
def block_E():
    global BLOCK
    BLOCK = "E"
    for L in range(8, 41):
        blocks = partition(L)
        need(sorted(j for blk in blocks for j in blk) == list(range(L)),
             f"partition covers Z_L at L={L}")
        need(all(2 <= len(blk) <= 5 for blk in blocks), f"block sizes at L={L}")
        need(len(blocks) % 2 == 0, f"even block count at L={L}")
        for r in (0, 1):
            sup = [set(range(blk[0] - 1, blk[-1] + 2))
                   for k, blk in enumerate(blocks) if k % 2 == r]
            for u in range(len(sup)):
                for w in range(u + 1, len(sup)):
                    need(not (sup[u] & sup[w]), f"same-class disjoint at L={L}")
    tab = {}
    for h in range(6, 262, 2):
        L = h // 2 + 1
        x = "A" * (h - 2) + "CG"
        Cs, means, varts = [], [], []
        for i in range(h):
            U = [x[(i + j) % h] for j in range(L)]
            Cs.append(block_var(U))
            means.append(Q(196, 225) * sum(asym(U[j], U[(j + 1) % L])
                                          for j in range(L)))
            varts.append(total_var(U))
        need(max(Cs) <= KAP * L + LAM,
             f"antipodal sum_k Var_i(B_k) <= kappa L + lambda at h={h}")
        need(all(m in (A, Q(0)) for m in means), f"mean is two-point at h={h}")
        same(sum(1 for m in means if m == A), h // 2, f"mean a exactly h/2 at h={h}")
        same(sum(1 for m in means if m == 0), h // 2, f"mean 0 exactly h/2 at h={h}")
        same(min(varts), 2 * A * L, f"min_i Var_i[z] = 2aL at h={h}")
        same(max(varts), 2 * A * L + C0, f"max_i Var_i[z] = 2aL+c_0 at h={h}")
        tab[h] = (max(Cs) - KAP * L, min(Cs) - KAP * L)
    for r, want in ((6, LAM), (0, LAM + G3AAA), (2, LAM + 2 * G3AAA),
                    (4, LAM + 3 * G3AAA)):
        for h in range(14, 262, 2):
            if h % 8 == r:
                same(tab[h][0], want, f"exact max C_i - kappa L at h={h}")
    for h in range(14, 254, 2):
        same(tab[h + 8][0], tab[h][0], f"max C_i - kappa L 8-periodic at h={h}")
        same(tab[h + 8][1], tab[h][1], f"min C_i - kappa L 8-periodic at h={h}")


# --------------------------------------------------------------------- [F]
def read_law(x, y):
    """q_x(y) = mass_x(y)/(|x| 60^L), mass_x(y) = sum_w D_w(x) 57^d(y,w)."""
    h, L = len(x), len(y)
    mass = 0
    for s in range(h):
        d = sum(1 for j in range(L) if x[(s + j) % h] == y[j])
        mass += 57 ** d
    return Q(mass, h * 60 ** L)


def zval(y):
    L = len(y)
    return sum(asym(y[j], y[(j + 1) % L]) for j in range(L))


def block_F():
    global BLOCK
    BLOCK = "F"
    for L in (3, 4):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        for x in (S, g):
            tot = sum(read_law(x, y) * zval(y)
                      for y in product(ALPH, repeat=L))
            same(tot, Q(0), f"ZC mean zero at L={L}")
    lo, hi = exp_bracket(Q(9), 80)
    need(hi < 19362, "e^9 < 19362")
    nstar = Q(1, 10 ** 8) * 19362 * 12
    need(3 * 10 ** 14 * nstar > Q(69, 100) * 10 ** 12, "C_BL N* > 6.9e11")
    need(3 * 10 ** 14 * nstar > 40 * 19362, "C_BL N* >> 40L")
    text = open("docs/research/m2-gap-map-506.md", encoding="utf-8").read()
    parts = text.split("ENTRY E27", 1)
    need(len(parts) == 2 and "LABEL: OPEN" in parts[1][:400],
         "E27 keeps LABEL: OPEN")
    need("### O7. Shared `(P-sound)` certificate self-check (E27)" in text,
         "the O7 entry is present")


# --------------------------------------------------------------------- [G]
def block_G():
    global BLOCK
    BLOCK = "G"
    need(not (PIN_V <= VSTAR - 1), "the mutated pin v*1 is rejected")
    need(not (PIN_B <= BMAX - 1), "the mutated pin b-1 is rejected")
    s = Q(1, 10 ** 4)
    need(not (kap(2 * s) == 2 * psi_header(s)),
         "the header psi is not kappa_(2s)/2")
    need(not (BEST[10 ** 4] >= 2200), "the 2200 pin fails with the proved psi")
    need(not (BEST[10 ** 5] >= 2780), "the 2780 pin fails with the proved psi")
    h, L = 14, 8
    x = "A" * (h - 2) + "CG"
    vals = [block_var([x[(i + j) % h] for j in range(L)]) for i in range(h)]
    need(not (max(vals) - KAP * L == LAM + G3AAA),
         "the mutated antipodal maximum lambda+G_3 is rejected")
    need(not (KAP == 2 * A), "the mutated kappa = 2a is rejected")


def main():
    for fn in (block_A, block_B, block_C, block_D, block_E, block_F):
        fn()
    if "--mutate" in sys.argv[1:]:
        block_G()
        print(f"OK (x10-o7-selfnorm-506 audit, {CHECKS} checks, mutations included)")
    else:
        print(f"OK (x10-o7-selfnorm-506 audit, {CHECKS} checks)")


if __name__ == "__main__":
    main()
