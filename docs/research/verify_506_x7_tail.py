#!/usr/bin/env python3
"""Exact verifier for docs/research/x7-tail-506.md (#506 milestone 2, leaf O1).

Standard library only; integers and Fractions only; no floating point in any
decision.  Window words are represented as bytes with entries in {0,1,2,3}
(A,C,G,T), which is exact integer data.

Blocks:
[A] Strip-arm constants (Delta guard, bracket <70, existing group guard),
    general-arm variance bound (r<=2) and the N_P threshold algebra,
    unchanged scheduling constants at Q=2.
[B] Abstract ring-instance checks for S = B^m W (one heavy cycle):
    B windows / vertices distinct, junction windows distinct and disjoint
    from B windows, single light path with distinct internal vertices,
    exit/entry on the cycle, abstract counts sum to h, heavy counts >=2.
[C] Strip instance at L=400 (p=398, B=A^397 C, W=G^399): ring checks,
    (D), R3, arms fail, mismatch-pair pattern (G,A) at distance 398 with
    d=397 and no B-window match.
[D] p>=L family at L=400 (B=A^398 C A^399 G, p=799, W=T^399): ring checks,
    (D), R3, arms fail, letter-T general pattern (e_T=0, d_T=399,
    N_T=(L-1)p) satisfying the general-arm threshold.
[E] Random LCG ring instance at L=400 (p=2000, |W|=800): ring checks,
    (D), R3, pair completeness at every distance t (every (a,b) occurs
    among B windows at offsets (0,t)), hence no degree-1 or degree-2
    annihilating pattern; best letter numerator N satisfies the
    general-arm threshold (so the general arm, not the annihilating
    search, decodes this instance).  The same pair-completeness check at
    L=30 (p=2000, m=3) is a mechanism instance outside the home slice.
[F] Part (b): threshold-nonemptiness constants (4/V^2 > 359/100, ratio
    step at L=400, base inequality at L=400) and the L=400, p=201
    not-(D) instance at h just above K: not (D), R3, and D > n0/4 at
    n0 = ceil(C' h^4 * 3 / 400) (B=h, u=3), plus its ring checks with
    m = m_K.

Finite checks are evidence for the listed instances and constants only;
the all-parameter statements are proved in the note.
"""

from fractions import Fraction

FAILURES = []


def check(cond, msg):
    if cond:
        print(f"[ok] {msg}")
    else:
        print(f"[FAIL] {msg}")
        FAILURES.append(msg)


V = Fraction(3307, 3136)
L400 = 400

# --------------------------------------------------------------------------
# exact integer roots / ceilings
# --------------------------------------------------------------------------

def ceil_fourth_root(n):
    lo, hi = 0, 1
    while hi ** 4 < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 4 >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ceil_K(L):
    """least K with K^2 * 3136^L >= L^2 * 3307^L  (K = ceil(L sqrt(V^L)))."""
    num = L * L * (3307 ** L)
    den = 3136 ** L
    lo, hi = 0, 1
    while hi * hi * den < num:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * den >= num:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ceil_div(a, b):
    return -(-a // b)


def ring_instance(L, B, W, m):
    """Abstract window data for S = B^m W (circular), B,W lists of ints.

    Returns dict with window lists and the abstract count map.
    B-window counts: m - occ[s], where occ[s] counts starts in the last
    L-1 positions of the B^m block with residue s mod p (those starts are
    junction windows).  Junction windows have count 1.
    """
    p = len(B)
    wlen = len(W)
    pre = bytes(B * 3)
    seg = pre + bytes(W) + bytes(B * 4)
    bb = bytes(B * 4)
    bwin = [bb[s:s + L] for s in range(p)]
    base = len(pre)
    jstarts = list(range(base - (L - 1), base + wlen))
    jwin = [seg[s:s + L] for s in jstarts]
    path = [seg[s:s + L - 1] for s in range(base - (L - 1), base + wlen + 1)]
    occ = [0] * p
    for x in range(p * m - (L - 1), p * m):
        occ[x % p] += 1
    cnt = {}
    for s, w in enumerate(bwin):
        cnt[w] = cnt.get(w, 0) + (m - occ[s])
    for w in jwin:
        cnt[w] = cnt.get(w, 0) + 1
    h = p * m + wlen
    return {
        "p": p, "wlen": wlen, "bwin": bwin, "jwin": jwin, "path": path,
        "cnt": cnt, "h": h, "m": m, "occ": occ,
        "bvert": {w[:-1] for w in bwin},
    }


def check_ring(L, B, W, m, label):
    """Assert the Lemma 7.1 (single-cycle ring) hypotheses for B^m W."""
    d = ring_instance(L, B, W, m)
    p, cnt, bwin, jwin, path, bvert = d["p"], d["cnt"], d["bwin"], d["jwin"], d["path"], d["bvert"]
    ok = True
    ok &= len(set(bwin)) == p
    ok &= len(bvert) == p
    # consecutive B windows: suffix of window s = prefix of window s+1
    ok &= all(bwin[s][1:] == bwin[(s + 1) % p][:-1] for s in range(p))
    ok &= len(set(jwin)) == len(jwin)
    ok &= len(set(jwin) & set(bwin)) == 0
    # light path edges are exactly the junction windows, in order
    ok &= all(jwin[i][:-1] == path[i] and jwin[i][1:] == path[i + 1]
              for i in range(len(jwin)))
    ok &= len(set(path[1:-1])) == len(path) - 2
    ok &= len(set(path[1:-1]) & bvert) == 0
    ok &= path[0] in bvert and path[-1] in bvert
    ok &= sum(cnt.values()) == d["h"]
    ok &= min(m - o for o in d["occ"]) >= 2
    ok &= all(cnt[w] == 1 for w in jwin)
    ok &= len(jwin) > 0  # a count-one window exists (primitivity argument)
    check(bool(ok), f"{label}: single-cycle ring hypotheses for S=B^m W "
                    f"(L={L}, p={p}, |W|={d['wlen']}, m has {len(str(m))} digits)")
    return d


def family_m(L, p, wlen):
    """least m with h=p*m+wlen >= H1 = ceil((L*4^L)^(1/4))."""
    H1 = ceil_fourth_root(L * (4 ** L))
    return ceil_div(H1 - wlen, p), H1


def check_D_R3(L, h, label):
    H1 = ceil_fourth_root(L * (4 ** L))
    K = ceil_K(L)
    K4 = max(64 * K, ceil_fourth_root((4 ** L) * K * L))
    check(h ** 4 >= L * 4 ** L, f"{label}: (D) first clause h^4 >= L*4^L")
    check(K <= h < K4, f"{label}: R3 membership K<=h<K4 (K={K}, h digits={len(str(h))})")
    check(H1 ** 4 >= L * 4 ** L and (H1 - 1) ** 4 < L * 4 ** L,
          f"{label}: H1 is the exact fourth-root ceiling")
    return K, K4, H1


# --------------------------------------------------------------------------
# [A] Strip and general-arm constants; scheduling
# --------------------------------------------------------------------------
print("== [A] constants ==")

# least absorption constant C' (from the audited span-p note, recomputed)
Kp = 2 ** 14
Cp = ceil_div(56 * (2 ** 14) * Kp + 7, 12)
check(Cp == 1252698796 and 12 * Cp - 56 * (2 ** 14) * Kp >= 7
      and 12 * (Cp - 1) - 56 * (2 ** 14) * Kp < 7,
      "[A] C' = 1252698796 is the least absorption constant")
check(max(626502316, Cp) == Cp, "[A] C_eff=C' at Q=2 (dominates C_Q(2))")
check(125 * 105000 * Cp < 2 ** 4148, "[A] scheduling unchanged: 125*c_eff < 2^4148 at Q=2")

# Strip bracket: [16/q + 1/q^2] * 4 / Delta^2 <= 70 / L^2 for Delta>127L/128, q>=1
strip_factor = Fraction(17 * 4 * 128 * 128, 127 * 127)
check(strip_factor < 70, f"[A] strip variance factor 4*17*(128/127)^2 = {strip_factor} < 70")
# with the existing guard m >= 2^14*K'*U^4/L = 2^28 U^4/L: per-group < 1/64
ok = all(Fraction(70, (2 ** 28) * L) < Fraction(1, 64) for L in range(2, 5000))
check(ok, "[A] strip per-group failure 70/(2^28 L) < 1/64 at the existing guard (L>=2 grid)")
check(all(Fraction(1, 2) ** (2 * (u + 4)) <= Fraction(1, 2) ** (u + 4) for u in range(3, 200)),
      "[A] majority bound 2^{-2g} <= 2^{-u-4}, g=u+4")

# General-arm variance bound Var <= r^2 alpha^{2r}/q + 1 <= 6 for r<=2, q>=1
alpha2 = Fraction(59 * 59, 56 * 56)
ok = True
for r in (1, 2):
    for q in range(1, 501):
        if Fraction(r * r) * alpha2 ** r / q + 1 > 6:
            ok = False
check(ok, "[A] general variance bound r^2 alpha^{2r}/q + 1 <= 6 for r in {1,2}, q>=1")
# threshold algebra: m >= (3C_eff/(28L)) U^4 gives failure <= Var*112L/(3C_eff N^2);
# N^2 >= 14336 L/C_eff with Var<=6 gives failure <= 1/64 (6*112/3*ceil-check below)
check(Fraction(6 * 112, 3) * 7168 == 14336 * 7168 // 1 or Fraction(6 * 7168, 3) == 14336,
      "[A] threshold constant: Var<=6 needs N^2 >= 6*7168*L/(3C_eff) = 14336 L/C_eff")
# exact identity: failure bound Var*4U^4/(m N^2) <= 1/64 iff m N^2 >= 256 U^4 Var
check(Fraction(4, 1) * 64 == 256, "[A] Chebyshev threshold factor 4*64=256")

# --------------------------------------------------------------------------
# [B/C] Strip instance at L=400: p=398
# --------------------------------------------------------------------------
print("== [C] strip instance L=400 p=398 ==")
L = L400
B = [0] * 397 + [1]
W = [2] * 399
m, H1 = family_m(L, len(B), len(W))
d = check_ring(L, B, W, m, "[C] strip instance")
h, p = d["h"], d["p"]
check_D_R3(L, h, "[C] strip instance")
check(127 * L // 128 == 396 and 396 < p < L, "[C] p=398 in the strip (127L/128, L)")
check(p > L // 2 and 4 * p + 2 > L, "[C] arms (B) and (C_Q) fail at p=398")
check(Fraction(p * p) < L * V ** L, "[C] arm (E) fails: p^2 < L V^L")
cnt = d["cnt"]
dpat = sum(c for w, c in cnt.items() if w[0] == 2 and w[p] == 0)
check(dpat == 397, f"[C] mismatch pattern (G,A) at distance 398 has d={dpat}")
check(all(not (w[0] == 2 and w[p] == 0) for w in set(d["bwin"])),
      "[C] no B window matches the strip pattern (annihilation)")

# --------------------------------------------------------------------------
# [D] p>=L family at L=400: B=A^398 C A^399 G (p=799), W=T^399
# --------------------------------------------------------------------------
print("== [D] p>=L T-family at L=400 ==")
B = [0] * (L - 2) + [1] + [0] * (L - 1) + [2]
W = [3] * (L - 1)
m, H1 = family_m(L, len(B), len(W))
d = check_ring(L, B, W, m, "[D] T-family")
h, p = d["h"], d["p"]
check(p == 799 and p >= L, "[D] p=799 >= L=400")
check_D_R3(L, h, "[D] T-family")
check(p > L // 2 and 4 * p + 2 > L, "[D] arms (B) and (C_Q) fail")
check(Fraction(p * p) < L * V ** L, "[D] arm (E) fails: p^2 < L V^L")
cnt = d["cnt"]
dh_T = sum(c for w, c in cnt.items() if w[0] == 3)
e_T = sum(1 for w in set(d["bwin"]) if w[0] == 3)
N_T = abs(dh_T * p - e_T * h)
check(e_T == 0 and dh_T == L - 1 and N_T == (L - 1) * p,
      f"[D] letter-T pattern: e_T=0, d_T={dh_T}, N_T={N_T}")
varT = alpha2 / L + 1
check(Fraction(N_T * N_T) >= varT * 7168 * L / (3 * Cp),
      "[D] letter-T numerator satisfies the general-arm threshold at C'=C_eff")

# --------------------------------------------------------------------------
# [E] Random LCG ring instance at L=400 (p=2000, |W|=800); L=30 mechanism
# --------------------------------------------------------------------------
print("== [E] random ring instances ==")


def lcg(n, seed):
    x = seed
    out = []
    for _ in range(n):
        x = (48271 * x) % 2147483647
        out.append(x % 4)
    return out


def pair_complete(bwin, L):
    """True iff every (a,b) occurs among B windows at offsets (0,t), all t."""
    for t in range(1, L):
        pairs = {(w[0], w[t]) for w in bwin}
        if len(pairs) < 16:
            return False
    return True


def best_letter_N(d):
    """max over letters a of |d_h(a) p - e_a h| from the abstract count map."""
    p, h, cnt = d["p"], d["h"], d["cnt"]
    best = 0
    for a in range(4):
        dh = sum(c for w, c in cnt.items() if w[0] == a)
        e = sum(1 for w in set(d["bwin"]) if w[0] == a)
        best = max(best, abs(dh * p - e * h))
    return best


L = L400
B = lcg(2000, 1234567)
W = lcg(800, 7654321)
m, H1 = family_m(L, len(B), len(W))
d = check_ring(L, B, W, m, "[E] random L=400 instance")
h, p = d["h"], d["p"]
check_D_R3(L, h, "[E] random L=400 instance")
check(Fraction(p * p) < L * V ** L and p > L // 2 and 4 * p + 2 > L,
      "[E] arms (B), (C_Q), (E) fail at p=2000, L=400")
check(pair_complete(d["bwin"], L),
      "[E] B windows contain every pair (a,b) at every distance t=1..399")
check({w[0] for w in d["bwin"]} == {0, 1, 2, 3},
      "[E] B windows contain every letter (no degree-1 annihilating pattern)")
Nbest = best_letter_N(d)
varL = alpha2 / L + 1
check(Nbest >= 1 and Fraction(Nbest * Nbest) >= varL * 7168 * L / (3 * Cp),
      f"[E] best letter numerator N={Nbest} satisfies the general-arm threshold")

# mechanism instance at L=30 (outside the home slice; m=3, no (D) claim)
L30 = 30
B30 = lcg(2000, 424242)
W30 = lcg(60, 425019)
d30 = check_ring(L30, B30, W30, 3, "[E] mechanism L=30 instance")
check(pair_complete(d30["bwin"], L30),
      "[E] L=30 mechanism: B windows contain every pair at every distance")

# --------------------------------------------------------------------------
# [F] Part (b): threshold constants and the L=400 p=201 instance at h~K
# --------------------------------------------------------------------------
print("== [F] part (b) ==")
a_frac = Fraction(4) / (V * V)
check(a_frac > Fraction(359, 100), "[F] 4/V^2 > 359/100")
check(Fraction(359, 100) * Fraction(400 ** 3, 401 ** 3) > 3,
      "[F] ratio (359/100)*(L/(L+1))^3 > 3 at L=400 (hence for all L>=400)")
check(Fraction(359, 100) ** 400 > 12 * Cp * 400 ** 3,
      "[F] base inequality (359/100)^400 > 12 C' 400^3 at L=400")

L = L400
K = ceil_K(L)
B = [0] * 200 + [1]
W = [2] * 399
p = len(B)
mk = ceil_div(K - len(W), p)
hk = p * mk + len(W)
check(mk >= 4, f"[F] part-(b) instance multiplicity m_K={mk} >= 4")
d = check_ring(L, B, W, mk, "[F] part-(b) L=400 instance")
check(d["h"] == hk, "[F] part-(b) h equals p*m_K+399")
K4 = max(64 * K, ceil_fourth_root((4 ** L) * K * L))
check(K <= hk < K4, "[F] part-(b) instance lies in R3")
check(hk ** 4 < L * 4 ** L, "[F] part-(b) instance has not (D) (first clause fails)")
n0 = ceil_div(Cp * hk ** 4 * 3, L)
check(4 * (4 ** L) > n0, "[F] D > n0/4 at n0=ceil(C' h^4*3/400) (B=h, u=3): dense guard fails")
check(4 ** L > n0, "[F] D > n0 (dense table allocation LD exceeds n0*L by factor D/n0)")
check(Fraction(p * p) < L * V ** L and p > L // 2,
      "[F] part-(b) instance arms (B),(E) fail; p=201<=127L/128 (span-p would apply if dense ran)")

print()
if FAILURES:
    print(f"{len(FAILURES)} CHECK(S) FAILED")
    raise SystemExit(1)
print("ALL CHECKS PASSED")
