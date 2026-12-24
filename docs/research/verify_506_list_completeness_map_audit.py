#!/usr/bin/env python3
"""Independent audit checker for list-completeness-map-506.md (#506, epsilon = 1/20).

Standard library only, no code shared with verify_506_list_completeness_map.py.
Run:  python3 -I verify_506_list_completeness_map_audit.py [--mutate] [--repo PATH]

PATH defaults to ./repo/docs/research next to this script, or to the script's
own directory when it sits in docs/research (blocks [P] and [Q]
read merged notes there; they are skipped, and count as failures under
--mutate, if the directory is missing).

Blocks
  [A] tau_W(L) recomputed by a closed-form integer root (not a search), the
      table, the crossover with 2L/5 - 1 (exhaustive 2..10^6), H_gamma3 tiers,
      including the tier-A range 400..999 the note does not state.
  [B] Theorem WS probability budget in exact rationals: Bernstein exponent
      >= ell >= ln(192 M^2) via a rational upper bound on ln 2, (E2)/(E3)
      union bounds, block budget, exact binomial amplification tail.
  [C] read constant c_WS: the guard g M H <= c c_B L^3 u for every u >= 3;
      m1/L is NOT monotone (sawtooth), the envelope is.
  [D] WSEP leader pass at the theorem's own threshold theta = p0 L + Delta on
      a real member (L = 400, h = 440): every read clustered to its window,
      majorities exact, assembly returns the truth; plus an exhaustive
      noiseless assembly check including windows that straddle the wrap.
  [E] membership: dmin >= 2 => primitive, singleton own-length fibre
      (exhaustive small words, own fibre enumeration); dmin >= D - (h - L).
  [F] Proposition D1: exact mean and variance of the per-read letter count
      (exhaustive small cases), Bernstein constant, rounding window exact.
  [G] LO-CP / Corollary CP: R(3) at k = 16 reproduces 71.7996 and CP's
      71.5416; R(3) = 71.7996 + 6 log2(k/16) for k = 32, 64, 128 (finding
      R-LC-1); LO-F's cheap-phase requirement at C = 3e14 fails at k = 64.
  [H] LC-K: LO-P second-half suprema 68/72/76/80 in exact rationals per
      integer interval, and the union budget for k <= 128.
  [I] the explicit witness L = 1000, h = 1100 (same construction), dmin by an
      independent prefix-sum method; class (A) and bounded-ambiguity (A_Q)
      emptiness by the exact averaging bound sum_s D_s <= 3h^2/4.
  [J] branch count of the regime table (>= 25 > 16).
  [K] tau_0 >= tau_* for every L >= 2: exhaustive to 10^5, analytic beyond.
  [L] R3 lies above 4.178e12 once L >= 842 (finding R-LC-3).
  [P] gap-map facts: E22 is the decoder remainder (OPEN, completeness), E35
      carries strip (P-complete), E30 label vs its audit status; and (after
      repair R-LC-2) the note's "not needed" line no longer lists E22.
  [Q] the stale-line quotes of note section 4 occur in the cited notes.
"""
import math
import os
import random
import sys
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
REPO = None
if "--repo" in sys.argv:
    REPO = sys.argv[sys.argv.index("--repo") + 1]
else:
    REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "repo", "docs", "research")
    # merged location (repair-time change): the script sits in docs/research itself
    _here = os.path.dirname(os.path.abspath(__file__))
    if not os.path.isdir(REPO) and os.path.isfile(os.path.join(_here, "m2-gap-map-506.md")):
        REPO = _here

LN2_HI = Fr(693148, 1000000)     # ln 2 < 0.693148
LN2_LO = Fr(693147, 1000000)     # ln 2 > 0.693147
P0 = Fr(29, 300)
LAM = Fr(14, 15)
SIG2 = P0 * (1 - P0)
CB = Fr(1, 52500)

N = 0
BAD = {}


def chk(blk, cond, msg):
    global N
    N += 1
    if not cond:
        BAD.setdefault(blk, []).append(msg)


def params(L):
    H = 2 * L
    m1 = 7 * (384 * L * L).bit_length()
    M = H * m1
    ell = (7 * (192 * M * M).bit_length() + 9) // 10
    a, b = SIG2.numerator, SIG2.denominator
    # least D >= 1 with 3 b D^2 - 2 ell b D - 6 ell a L >= 0 (closed form + fix-up)
    qa, qb, qc = 3 * b, -2 * ell * b, -6 * ell * a * L
    disc = qb * qb - 4 * qa * qc
    r = math.isqrt(disc)
    D = max(1, (-qb + r) // (2 * qa))
    f = lambda x: qa * x * x + qb * x + qc >= 0
    while not f(D):
        D += 1
    while D > 1 and f(D - 1):
        D -= 1
    tau = (450 * D + 195) // 196
    return H, m1, M, ell, D, tau


# ------------------------------------------------------------------ [A]
def blk_A():
    b = "A"
    table = {400: 131, 1000: 200, 4000: 389, 10000: 623, 10 ** 6: 6615}
    for L, v in table.items():
        chk(b, params(L)[5] == v, "table L=%d" % L)
    last_fail, first_ok = None, None
    for L in range(2, 10 ** 6 + 1):
        t = params(L)[5]
        if 5 * t <= 2 * L - 5:
            if first_ok is None:
                first_ok = L
        else:
            last_fail = L
    chk(b, last_fail == (302 if not MUT else 290), "last failure %s" % last_fail)
    chk(b, first_ok == 285, "first success %s" % first_ok)
    # tier checks: 13L/50-1 (L>=4000), 29L/100-1 (1000..3999), 8L/25-1 (400..999)
    badB = [L for L in range(1000, 4000) if 100 * params(L)[5] > 29 * L - 100]
    badC = [L for L in range(4000, 200001) if 50 * params(L)[5] > 13 * L - 50]
    chk(b, not badB and not badC, "tiers B/C")
    badA = [L for L in range(400, 1000) if 25 * params(L)[5] > 8 * L - 25]
    # the note states only "fails at 400"; exact: fails on 400..443 except 435
    chk(b, badA == [L for L in range(400, 444) if L != 435], "tier A failures %s" % badA[-3:])
    chk(b, params(435)[5] * 25 <= 8 * 435 - 25, "L=435 passes")


# ------------------------------------------------------------------ [B]
def blk_B():
    b = "B"
    for L in list(range(2, 3000)) + [10 ** e for e in range(4, 13)]:
        H, m1, M, ell, D, tau = params(L)
        # Bernstein exponent D^2/(2(sig2 L + D/3)) >= ell
        chk(b, Fr(D * D) / (2 * (SIG2 * L + Fr(D, 3))) >= ell, "Bern L=%d" % L)
        # ell >= ln(192 M^2): ln x <= bitlen(x) ln 2 < bitlen * 0.693148 <= ell
        x = 192 * M * M
        chk(b, x.bit_length() * LN2_HI <= ell, "ell L=%d" % L)
        # cross margin lambda^2 tau >= 2 Delta
        chk(b, LAM * LAM * tau >= 2 * D, "cross L=%d" % L)
        # (E2): H e^{-m1/8} <= 1/192  <=>  m1/8 >= ln(192 H) ; use ln y <= bitlen(y) ln2
        chk(b, Fr(m1, 8) >= (192 * H).bit_length() * LN2_HI, "E2 L=%d" % L)
        # (E3): H L e^{-0.2025 m1} <= 1/192
        chk(b, Fr(2025, 10000) * m1 >= (192 * H * L).bit_length() * LN2_HI, "E3 L=%d" % L)
    pb = Fr(1, 384) + Fr(2, 192)
    chk(b, pb == Fr(5, 384) and pb < Fr(1, 64), "block")
    pmut = pb if not MUT else Fr(1, 10)
    for u in range(3, 200):
        g = (u + 1) // 2
        need = (g + 1) // 2            # vote fails only if >= g/2 blocks fail
        tail = sum(Fr(math.comb(g, j)) * pmut ** j * (1 - pmut) ** (g - j) for j in range(need, g + 1))
        chk(b, tail <= Fr(1, 2 ** u), "amp u=%d" % u)


# ------------------------------------------------------------------ [C]
def blk_C():
    b = "C"
    c_all = Fr(6 * 10 ** 6) if not MUT else Fr(5 * 10 ** 6)
    c400 = Fr(7 * 10 ** 4)
    ups = 0
    prev = None
    worst400 = Fr(0)
    for L in range(2, 200001):
        m1 = params(L)[1]
        r = Fr(m1, L)
        if prev is not None and r > prev:
            ups += 1
        prev = r
        for u in (3, 4, 5, 6):        # ceil(u/2)/u is maximal at u = 3
            g = (u + 1) // 2
            ok_all = g * (2 * L * m1) * (2 * L) <= c_all * CB * L ** 3 * u
            if not ok_all:
                chk(b, False, "c_WS L=%d u=%d" % (L, u))
            if L >= 400:
                chk(b, g * 4 * L * L * m1 <= c400 * CB * L ** 3 * u, "c400 L=%d" % L)
        if L >= 400:
            worst400 = max(worst400, Fr(8, 3) * m1 / (CB * L))
    chk(b, ups > 0, "m1/L sawtooth exists (note's 'm1/L decreases' is false pointwise)")
    chk(b, worst400 == Fr(8, 3) * 182 / (CB * 400), "worst at L=400")
    # envelope for L > 2e5: 7 (log2(384 L^2) + 1)/L decreasing; check at 2e5
    L = 200000
    env = Fr(8, 3) * 7 * (Fr(math.ceil(math.log2(384 * L * L) * 10 ** 6), 10 ** 6) + 1) / (CB * L)
    chk(b, env <= c400, "envelope")


# ------------------------------------------------------------------ [D]
CODE = {"A": 0, "C": 1, "G": 2, "T": 3}


def pack(w):
    v = 0
    for i, ch in enumerate(w):
        v |= CODE[ch] << (2 * i)
    return v


def ham2(x, y, lowmask):
    z = x ^ y
    return ((z | (z >> 1)) & lowmask).bit_count()


def channel(w, rng):
    out = []
    for ch in w:
        r = rng.random()
        if r < 0.05:
            out.append([c for c in "ACGT" if c != ch][int(r * 60) % 3])
        else:
            out.append(ch)
    return "".join(out)


def canon(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def assemble(words, L):
    if len(words) <= L or len(set(words)) != len(words):
        return None
    pre = {}
    for i, w in enumerate(words):
        pre.setdefault(w[:L - 1], []).append(i)
    succ = []
    for w in words:
        s = pre.get(w[1:], [])
        if len(s) != 1:
            return None
        succ.append(s[0])
    seen, cur, out = set(), 0, []
    for _ in range(len(words)):
        if cur in seen:
            return None
        seen.add(cur)
        out.append(words[cur][0])
        cur = succ[cur]
    if cur != 0 or len(seen) != len(words):
        return None
    return canon("".join(out))


def window_dmin(S, L):
    h = len(S)
    best = L
    for s in range(1, h):
        diff = [1 if S[i] != S[(i + s) % h] else 0 for i in range(h)]
        pre = [0]
        for v in diff + diff:
            pre.append(pre[-1] + v)
        best = min(best, min(pre[x + L] - pre[x] for x in range(h)))
    return best


def blk_D():
    b = "D"
    rng = random.Random(13013)
    L, h = 400, 440
    H, m1, M, ell, Dl, tau = params(L)
    S = "".join(rng.choice("ACGT") for _ in range(h))
    dm = window_dmin(S, L)
    chk(b, dm >= tau, "member dmin=%d tau=%d" % (dm, tau))
    theta = P0 * L + Dl if not MUT else P0 * L - Dl
    lowmask = int("01" * L, 2)
    W = [(S + S)[x:x + L] for x in range(h)]
    seeds, origin, members = [], [], []
    per = 24
    starts = [x for x in range(h) for _ in range(per)]
    rng.shuffle(starts)
    misassigned = 0
    capped = False
    for x in starts:
        r = channel(W[x], rng)
        e = pack(r)
        best, bi = None, -1
        for i, sd in enumerate(seeds):
            d = ham2(e, sd, lowmask)
            if 300 * d <= theta * 300 and (best is None or d < best):
                best, bi = d, i
        if bi < 0:
            if len(seeds) >= H:
                capped = True
                break
            seeds.append(e)
            origin.append(x)
            members.append([r])
        else:
            if origin[bi] != x:
                misassigned += 1
            members[bi].append(r)
    chk(b, not capped and len(seeds) == h and misassigned == 0,
        "clusters seeds=%d mis=%d" % (len(seeds), misassigned))
    maj = []
    for mem in members:
        col = []
        for j in range(L):
            cnt = {}
            for r in mem:
                cnt[r[j]] = cnt.get(r[j], 0) + 1
            col.append(max("ACGT", key=lambda c: (cnt.get(c, 0), -"ACGT".index(c))))
        maj.append("".join(col))
    chk(b, sorted(maj) == sorted(W), "majorities exact")
    chk(b, assemble(maj, L) == canon(S), "assembly")
    # exhaustive noiseless assembly incl. wrap-straddling windows
    import itertools
    good = fails = dm1_fail = 0
    for hh in range(4, 11):
        for LL in range(2, hh):
            if not (LL < hh < 2 * LL):
                continue
            for tup in itertools.product("AC", repeat=hh):
                w = "".join(tup)
                if w != canon(w):
                    continue
                ws = [(w + w)[x:x + LL] for x in range(hh)]
                d = window_dmin(w, LL)
                out = assemble(sorted(set(ws)), LL) if len(set(ws)) == hh else None
                if d >= 2:
                    good += 1
                    if out != w:
                        fails += 1
                elif d == 1 and out is None:
                    dm1_fail += 1
    chk(b, good > 50 and fails == 0, "noiseless assembly good=%d fails=%d" % (good, fails))
    chk(b, dm1_fail > 0, "dmin=1 assembly can fail (tau_W >= 2 is used)")


# ------------------------------------------------------------------ [E]
def blk_E():
    b = "E"
    import itertools
    cases = bad = 0
    for alph, hmax in (("AC", 10), ("ACG", 7)):
        for LL in range(2, 6):
            for hh in range(LL + 1, min(hmax, 2 * LL - 1) + 1):
                spec = {}
                reps = {}
                for tup in itertools.product(alph, repeat=hh):
                    w = "".join(tup)
                    c = canon(w)
                    if c in reps:
                        continue
                    reps[c] = w
                    key = tuple(sorted((w + w)[x:x + LL] for x in range(hh)))
                    spec.setdefault(key, []).append(c)
                for c in reps:
                    d = window_dmin(c, LL)
                    thr = 2 if not MUT else 1
                    if d >= thr:
                        cases += 1
                        prim = len({c[i:] + c[:i] for i in range(hh)}) == hh
                        key = tuple(sorted((c + c)[x:x + LL] for x in range(hh)))
                        if not (prim and len(spec[key]) == 1):
                            bad += 1
    chk(b, cases > 300 and bad == 0, "membership cases=%d bad=%d" % (cases, bad))
    rng = random.Random(77)
    for _ in range(200):
        LL = rng.randint(3, 10)
        hh = rng.randint(LL, 2 * LL)
        S = "".join(rng.choice("ACGT") for _ in range(hh))
        Dv = min(sum(S[i] != S[(i + s) % hh] for i in range(hh)) for s in range(1, hh))
        chk(b, window_dmin(S, LL) >= Dv - (hh - LL), "dmin vs D")


# ------------------------------------------------------------------ [F]
def blk_F():
    b = "F"
    K_same, K_diff = Fr(19, 20), Fr(1, 60)
    for LL in range(2, 7):
        for hh in range(LL + 1, LL + 6):
            S = "A" * (hh - 1) + "C"
            for x in "ACG":
                # exact per-read law of the count of letter x
                means, varis = [], []
                for st in range(hh):
                    ps = [K_same if S[(st + j) % hh] == x else K_diff for j in range(LL)]
                    means.append(sum(ps))
                    varis.append(sum(p * (1 - p) for p in ps))
                mu = sum(means) / hh
                var = sum(varis) / hh + sum((m - mu) ** 2 for m in means) / hh
                f = Fr(S.count(x), hh)
                chk(b, mu == LL * (Fr(1, 60) + LAM * f), "mean L=%d h=%d %s" % (LL, hh, x))
                bound = Fr(1, 5) * LL if not MUT else Fr(1, 100) * LL
                chk(b, var <= bound, "var L=%d h=%d %s" % (LL, hh, x))
    # Bernstein constant c_D1 c_B lambda^2/7.68 >= ln 2 + (ln 8)/3 = 2 ln 2
    chk(b, Fr(10 ** 6) * CB * LAM * LAM / Fr(768, 100) >= 2 * LN2_HI, "D1 constant")
    # rounding: |e| < lambda L/(4h^2) => round(lambda L/(lambda L/h + e)) = h, exact endpoints
    for LL in (2, 3, 50, 999):
        for hh in (LL + 1, LL + 7, 3 * LL, 10 ** 4 * LL):
            for sg in (1, -1):
                e = sg * LAM * LL / (4 * hh * hh)
                val = LAM * LL / (LAM * LL / hh + e)      # endpoint value (open interval)
                chk(b, hh - Fr(1, 2) < val < hh + Fr(1, 2), "round L=%d h=%d" % (LL, hh))


# ------------------------------------------------------------------ [G]
def R_lo(k, t):
    eta = 1 + math.log(64 * k) + t * math.log(2)
    return 4 * ((eta + 1.01) / 2 + math.log(8 * k) + t * math.log(2)) / ((t - 2) * math.log(2))


def blk_G():
    b = "G"
    r16 = R_lo(16, 3)
    chk(b, 71.79 < r16 <= 71.8, "R(3) k=16 = %.4f" % r16)
    for t in [3 + i / 50 for i in range(1, 2000)]:
        if R_lo(16, t) > r16:
            chk(b, False, "R not decreasing at %s" % t)
    # Corollary CP (subsampled): 4(1.5(t + log2 8k) + 2/ln2)/(t - 2) at t = 3
    cp = 4 * (1.5 * (3 + math.log2(128)) + 2 / math.log(2)) / 1
    chk(b, abs(cp - 71.5416) < 1e-3, "CP 71.5416 got %.4f" % cp)
    for j, k in ((5, 32), (6, 64), (7, 128)):
        r = R_lo(k, 3)
        chk(b, abs(r - (r16 + 6 * (j - 4))) < 1e-9, "R(3) k=%d" % k)
        claim = 71.8 if MUT else r16 + 6 * (j - 4)
        chk(b, r > 71.8 if not MUT else r <= claim, "k=%d exceeds 71.8: %.4f" % (k, r))
    # LO-F cheap-phase requirement 1 + (1/2) ln(64k/delta) + ln(8k/delta) <= 4.52 t at t = 3
    req = lambda k: 1 + 0.5 * (math.log(64 * k) + 3 * math.log(2)) + math.log(8 * k) + 3 * math.log(2)
    chk(b, req(16) <= 4.52 * 3 and req(32) <= 4.52 * 3, "cheap k<=32")
    chk(b, req(64) > 4.52 * 3, "cheap k=64 fails at C=3e14 constants")


# ------------------------------------------------------------------ [H]
def blk_H():
    b = "H"
    # ratio on t in (i, i+1], s = i+1: f(t) = 4(((i+11)/2) + log2(8k) + t)/(t - 2), decreasing,
    # supremum at t -> i+ ; at t = 3 exactly s = 3: 4(6.5 + log2 8k + 3)/1
    for j in range(4, 8):
        k = 2 ** j
        lg = 3 + j
        sup = max(Fr(4) * (Fr(i + 11, 2) + lg + i) / (i - 2) for i in range(3, 2000))
        at3 = Fr(4) * (Fr(13, 2) + lg + 3)
        want = {4: 68, 5: 72, 6: 76, 7: 80}[j]
        if MUT and j == 6:
            want = 72
        chk(b, sup == want and at3 < want, "LO-P sup k=%d = %s" % (k, sup))
    for k in range(2, 129):
        chk(b, (k - 1) * (Fr(1, 1024) + Fr(1, 8 * k)) < Fr(1, 4), "budget k=%d" % k)


# ------------------------------------------------------------------ [I]
def blk_I():
    b = "I"
    L, h, p = 1000, 1100, 275
    rng = random.Random(506)
    u = [rng.choice("ACGT") for _ in range(p)]
    S = [u[i % p] for i in range(h)]
    for i in range(h):
        if rng.random() < 0.2:
            S[i] = rng.choice([c for c in "ACGT" if c != S[i]])
    S = "".join(S)
    dm = window_dmin(S, L)
    tw = params(L)[5]
    chk(b, dm == (353 if not MUT else 352), "witness dmin=%d" % dm)
    chk(b, tw <= dm < 2 * L / 5 - 1 and L < h < 6 * L / 5, "witness in H_WS minus W_R1")

    def ah(hh, A):
        bb = (hh - 1).bit_length()
        x = A * hh * bb
        r = math.isqrt(x)
        return r + (r * r < x)
    # (A): D >= 2k + 5 a_h for all s != 0; sum_{s!=0} D_s <= 3h^2/4 => empty unless
    # (h-1)(2 + 5 a_h) <= 3h^2/4 (k >= 1)
    first = next(hh for hh in range(3, 50000) if 4 * (hh - 1) * (2 + 5 * ah(hh, 16)) <= 3 * hh * hh)
    chk(b, first == 9962, "(A) first possibly nonempty h=%d" % first)
    AQ = {1: 47, 2: 51, 3: 53, 4: 56, 5: 56, 6: 57}
    for Q, A in AQ.items():
        ok = all(4 * (hh - Q) * (2 + 12 * (Q + 1) * ah(hh, A)) > 3 * hh * hh
                 for hh in list(range(Q + 2, 20000)) + list(range(20000, 962594, 997)))
        chk(b, ok, "(A_Q) empty below 9.6e5, Q=%d" % Q)
    # the averaging bound itself: sum_{s!=0} D_s = h^2 - sum_a c_a^2 on random words
    for _ in range(50):
        hh = rng.randint(5, 40)
        w = "".join(rng.choice("ACGT") for _ in range(hh))
        tot = sum(sum(w[i] != w[(i + s) % hh] for i in range(hh)) for s in range(1, hh))
        chk(b, tot == hh * hh - sum(w.count(c) ** 2 for c in "ACGT") and 4 * tot <= 3 * hh * hh, "avg")


# ------------------------------------------------------------------ [J]
def blk_J():
    b = "J"
    rows = ["SHORT tag 10", "G*", "sepgen", "V", "ACAG", "ANCHOR", "out12", "out_inv16",
            "out_eu16", "k-mer decoder", "folding", "B_R1*", "separated length cert",
            "bounded-ambiguity cert", "gap-elimination markers", "WSEP", "clustering B*",
            "B_gamma3", "ONEDEF", "out_7^(Q) (>= 1 Q)", "span-p arm", "strip arm",
            "single-cycle arm", "multi-cycle arm", "monotone lap"]
    k = len(rows)
    chk(b, k >= 25 and (k > 16 if not MUT else k <= 16), "family size %d > 16" % k)


# ------------------------------------------------------------------ [K]
def tau0(L):
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)


def taus(L):
    return math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)


def blk_K():
    b = "K"
    for L in range(2, 100001):
        c = taus(L) if not MUT else 30 * taus(L)
        if tau0(L) < c:
            chk(b, False, "tau0<tau* L=%d" % L)
    chk(b, True, "exhaustive")
    # analytic for L >= 1e5: tau0 >= sqrt(L ln L/0.4355) >= 479; tau* <= 2 ln L/1.255 + 3;
    # sqrt(L ln L / 0.4355) / (2 ln L) = sqrt(L/(0.4355 ln L))/2 is increasing for L >= 3
    L = 10 ** 5
    chk(b, math.sqrt(L * math.log(L) / 0.4355) > 2 * math.log(L) / 1.255 * 1.5 + 3 + 2.5, "analytic")


# ------------------------------------------------------------------ [L]
def blk_L():
    b = "L"
    V = Fr(3307, 3136)
    hm = Fr(4178, 1000) * 10 ** 12
    def K(L):   # least k >= L with k^2 3136^L >= L^2 3307^L
        lo = L
        hi = max(L, int(L * math.exp(L / 2 * math.log(3307 / 3136))) + 2)
        while lo < hi:
            mid = (lo + hi) // 2
            if mid * mid * 3136 ** L >= L * L * 3307 ** L:
                hi = mid
            else:
                lo = mid + 1
        return lo
    above = [L for L in range(800, 901) if K(L) > hm]
    chk(b, above and above[0] == (842 if not MUT else 800) and above == list(range(above[0], 901)),
        "R3 above 4.178e12 from L=%s" % (above[0] if above else None))


# ------------------------------------------------------------------ [P]
def entry(text, e):
    i = text.find("ENTRY %s\n" % e)
    if i < 0:
        return ""
    j = text.find("\nENTRY ", i + 5)
    return text[i:j if j > 0 else None]


def blk_P():
    b = "P"
    gm = os.path.join(REPO, "m2-gap-map-506.md")
    note = os.path.join(os.path.dirname(os.path.abspath(__file__)), "list-completeness-map-506.md")
    if not (os.path.isfile(gm) and os.path.isfile(note)):
        print("  [P] skipped (repo or note missing)")
        chk(b, not MUT, "skip")
        return
    g = open(gm, encoding="utf-8").read()
    t = open(note, encoding="utf-8").read()
    e22 = entry(g, "E22")
    chk(b, "NODE: X10' decoder remainder" in e22 and "LABEL: OPEN" in e22, "E22 is decoder remainder")
    line = [x for x in t.splitlines() if "not needed:" in x]
    # Before repair R-LC-2 this checked that the tree said "E20-E23" (the finding). After the
    # repair it checks that the repaired line no longer lists E22 (repair-time change).
    fixed = bool(line) and "E20-E23" not in line[0] and "E22" not in line[0] and "E20, E21" in line[0]
    chk(b, fixed != MUT, "repaired tree line drops E22 (R-LC-2)")
    e35 = entry(g, "E35")
    chk(b, "strip (P-complete)" in e35, "E35 includes strip (P-complete)")
    e30 = entry(g, "E30")
    chk(b, "LABEL: PROVED-UNAUDITED" in e30 and "**PASS**" in e30, "E30 label vs audit")


# ------------------------------------------------------------------ [Q]
QUOTES = [
    ("blcheap-506.md", "not independently audited"),
    ("blcheap-506-review.md", "Independent audit"),
    ("nearpercontest-506.md", "not independently audited"),
    ("nearpercontest-506.md", "no independent audit"),
    ("sepgen-506.md", "unaudited"),
    ("tournament-composition-506.md", "Not audited."),
    ("tournament-composition-506.md", "X5(5)` (O8, OPEN)"),
    ("tournament-composition-506.md", "`X10'` on the decoder remainder (O4)"),
    ("knownb-506.md", "several subclasses are `h`-correct without a certificate"),
    ("blcheap-506.md", "2.76*10^-6"),
    ("m2-gap-map-506.md", "large-L near-twin band below D_thr(L,t) remains OPEN"),
    ("m2-gap-map-506.md", "M2 closes if O1, O2, O3, O4 and O5 are all proved"),
    ("m2-gap-map-506.md", "Attack the shared `(P-sound)` self-check (O7)"),
    ("m2-gap-map-506.md", "currently only `(P-complete)` on"),
    ("separated-alignment-506.md", "no selection rule among wrong proposed lengths is"),
    ("m2-gap-map-506.md", "x10-r1-bounded-506.md"),
]


def blk_Q():
    b = "Q"
    if not os.path.isdir(REPO):
        print("  [Q] skipped (repo missing)")
        chk(b, not MUT, "skip")
        return
    qs = list(QUOTES)
    if MUT:
        qs.append(("m2-gap-map-506.md", "this sentence is not in the gap map 4242"))
    for f, q in qs:
        p = os.path.join(REPO, f)
        txt = open(p, encoding="utf-8").read() if os.path.isfile(p) else ""
        chk(b, q in " ".join(txt.split()), "%s: %s" % (f, q))


def main():
    blocks = [("A", blk_A), ("B", blk_B), ("C", blk_C), ("D", blk_D), ("E", blk_E), ("F", blk_F),
              ("G", blk_G), ("H", blk_H), ("I", blk_I), ("J", blk_J), ("K", blk_K), ("L", blk_L),
              ("P", blk_P), ("Q", blk_Q)]
    for name, fn in blocks:
        fn()
    names = "".join(n for n, _ in blocks)
    if MUT:
        caught = [n for n in names if n in BAD]
        print("mutations caught: %s (%d/%d)" % ("".join(caught), len(caught), len(names)))
        print("FAIL: --mutate run (expected)" if len(caught) == len(names) else
              "ERROR: undetected mutation in %s" % [n for n in names if n not in BAD])
        sys.exit(1)
    if BAD:
        for k in sorted(BAD):
            print("FAIL [%s] %d: %s" % (k, len(BAD[k]), BAD[k][:3]))
        sys.exit(1)
    print("OK: %d checks passed" % N)


if __name__ == "__main__":
    main()
