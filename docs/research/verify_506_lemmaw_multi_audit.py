#!/usr/bin/env python3
"""Independent audit verifier for docs/research/lemmaw-multi-506.md (#506, M2, O7).

Written from scratch for the audit; no code is shared with
docs/research/verify_506_lemmaw_multi.py (different algorithms and
structure throughout: double-binomial point pmf instead of convolved pmf
lists, integer-count joint DP with explicit per-case weights instead of
Fraction polynomial dicts, independent elimination/LDL routines).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Prints an exact check count and OK.

Blocks
  [A] M1 foundations: exact a_d tables via the double-binomial sum;
      the M1 bound checked exactly on small L; the lr-order boundary
      inequality; P_d(K+1) <= P_0(K+1) at the repaired range start and
      its documented failure at small L; log-concavity spot checks.
  [B] two-run family L = 4..12 with the CORRECT joint law (mixed-case
      (1,1) weight 1/30, with an explicit weight-sum-to-one check on
      every transition case and joint-vs-marginal consistency checks):
      spectra, K = L+2, exact Delta/eta and Var/eta^2 against the
      note's display values, oracle gains, monotonicity, participation
      ratios, the L = 10 prefix growth, the far-average factor, the
      middle/extreme ratio, and (H-cov) PSD instances.
  [C] order-2 pair AACACC/AACCAC (L = 4,5) gains.
  [D] exponential certificates: 25-step ratio bounds (fresh polynomial
      code), the valid upper power link, the repaired lower power link
      via e >= 65/24, the repaired (24/65) lower base at L = 10000..24,
      the upper base L = 2..74, the corrected Chernoff constant
      (m = 103/1500), ln 59 >= 4, and 1 <= 2 e^{-693/1000}.
  [E] final constants: n_L spots at C0 = 1, the M3 thresholds (tight
      and stated), monotone steps, the M4 threshold, the variance
      chain, and the regime bound.
  [F] scope pins on the note text (OPEN/E27/epsilon/no-lower-bound/
      context-only/(6.1)/Blind labels).
  [G] exact two-atom counterexample: equal means, equal variances, yet
      a 29/32-vs-0 interval separation (so SNR^2 < 1 alone never rules
      out a threshold test).
"""

from fractions import Fraction as Fr
from math import comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


# ---------------------------------------------------------------- pmf --
def pmf_point(L, d, k):
    """P_d(k) = Pr[Bin(L-d,1/20)+Bin(d,59/60)=k], direct double sum."""
    tot = Fr(0)
    for j in range(max(0, k - (L - d)), min(d, k) + 1):
        tot += Fr(comb(d, j) * comb(L - d, k - j)
                   * pow(59, j) * pow(19, L - d - k + j),
                   pow(60, d) * pow(20, L - d))
    return tot


def am_pair(L, d):
    """(a_d, m_d) of the note, normalised by eta_L."""
    K = L // 25
    sa = Fr(0)
    sm = Fr(0)
    for k in range(K + 1, L + 1):
        p = pmf_point(L, d, k)
        sa += p * Fr(1 if k % 2 == 0 else -1, pow(59, k))
        sm += p * Fr(1, pow(59, 2 * k))
    return Fr(pow(59, K + 1)) * sa, Fr(pow(59, 2 * (K + 1))) * sm


def dist_str(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def spectrum_counts(x, L):
    h = len(x)
    c = {}
    for i in range(h):
        w = "".join(x[(i + j) % h] for j in range(L))
        c[w] = c.get(w, 0) + 1
    return c


def two_run(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


# ------------------------------------------------------- joint law ----
# Per-position transition weights on scale 60 (integers; each case must
# sum to 60).  The mixed cases carry (1,1) weight 2 = 2*1/60 = 1/30.
def trans_weights(vi, wi, wpi):
    if wi == wpi:
        if vi == wi:
            return {(0, 0): 57, (1, 1): 3}
        return {(0, 0): 1, (1, 1): 59}
    if vi == wi:
        return {(0, 1): 57, (1, 0): 1, (1, 1): 2}
    if vi == wpi:
        return {(0, 1): 1, (1, 0): 57, (1, 1): 2}
    return {(0, 1): 1, (1, 0): 1, (1, 1): 58}


def joint_counts(v, w, wp, L):
    """Joint (k,k') count table for one clean window v; total 60^L."""
    dp = {(0, 0): 1}
    for i in range(L):
        tr = trans_weights(v[i], w[i], wp[i])
        nd = {}
        for (k1, k2), c in dp.items():
            for (d1, d2), q in tr.items():
                key = (k1 + d1, k2 + d2)
                if key[0] <= L and key[1] <= L:
                    nd[key] = nd.get(key, 0) + c * q
        dp = nd
    return dp


def family_data(S, g, L):
    """Exact normalised means/covariance for T = supp(p_g)."""
    hs, hg = len(S), len(g)
    cs, cg = spectrum_counts(S, L), spectrum_counts(g, L)
    W = sorted(cg.keys())
    K = L // 25
    a = {}
    for d in range(L + 1):
        a[d], _ = am_pair(L, d)

    def phi(xc, h, w):
        return sum(Fr(c, h) * a[dist_str(v, w)] for v, c in xc.items())

    phig = {w: phi(cg, hg, w) for w in W}
    phiS = {w: phi(cs, hs, w) for w in W}
    Delta = {w: phig[w] - phiS[w] for w in W}
    scale = Fr(pow(60, L))
    norm = Fr(pow(59, 2 * (K + 1)))
    M = {}
    for i, w in enumerate(W):
        for wp in W[i:]:
            tot = Fr(0)
            for s in range(hg):
                v = [g[(s + i) % hg] for i in range(L)]
                dp = joint_counts(v, w, wp, L)
                val = Fr(0)
                for (k1, k2), c in dp.items():
                    if k1 > K and k2 > K:
                        val += Fr(c, pow(59, k1 + k2))
                tot += val
            # E[F_w F_wp]/eta^2, then subtract the product of means
            j = tot * norm / (Fr(hg) * scale)
            M[(w, wp)] = j - phig[w] * phig[wp]
            M[(wp, w)] = M[(w, wp)]
    return W, Delta, M, phig, phiS


def gauss_jordan(M, b, keys):
    """Solve M c = b exactly (independent elimination order)."""
    n = len(keys)
    rows = [[M[(w, wp)] for wp in keys] + [b[w]] for w in keys]
    where = [-1] * n
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, n):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            return None
        rows[r], rows[piv] = rows[piv], rows[r]
        where[col] = r
        pv = rows[r][col]
        rows[r] = [v / pv for v in rows[r]]
        for i in range(n):
            if i != r and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [rows[i][j] - f * rows[r][j] for j in range(n + 1)]
        r += 1
    if any(w == -1 for w in where):
        return None
    return {keys[col]: rows[where[col]][n] for col in range(n)}


def ldl_pivots(mat):
    """LDL^T pivot sequence of a symmetric rational matrix (fresh code)."""
    n = len(mat)
    work = [row[:] for row in mat]
    out = []
    for j in range(n):
        piv = work[j][j]
        out.append(piv)
        if piv == 0:
            continue
        for i in range(j + 1, n):
            mult = work[i][j] / piv
            if mult != 0:
                for k in range(j, n):
                    work[i][k] = work[i][k] - mult * work[j][k]
    return out


# ---------------------------------------------------------------- [A]
def block_A():
    # [A1] transition weights sum to one in every case (audit of the
    # joint-law bug class: the packet's mixed cases summed to 31/30).
    for vi in "ACGT":
        for wi in "ACGT":
            for wpi in "ACGT":
                tr = trans_weights(vi, wi, wpi)
                check(sum(tr.values()) == 60,
                      f"[A1] weights sum to 60 {vi}{wi}{wpi}")
                # marginal consistency: dk1 law matches the single read
                m1 = Fr(0)
                for (d1, d2), q in tr.items():
                    if d1 == 1:
                        m1 += Fr(q, 60)
                want = (Fr(1, 20) if vi == wi else Fr(59, 60))
                check(m1 == want, f"[A1] dk1 marginal {vi}{wi}{wpi}")
                m2 = Fr(0)
                for (d1, d2), q in tr.items():
                    if d2 == 1:
                        m2 += Fr(q, 60)
                want2 = (Fr(1, 20) if vi == wpi else Fr(59, 60))
                check(m2 == want2, f"[A1] dk2 marginal {vi}{wi}{wpi}")

    # [A2] log-concavity of P_d (supports the R-AUD1 unimodality repair).
    for L in range(2, 25):
        for d in range(L + 1):
            ps = [pmf_point(L, d, k) for k in range(L + 1)]
            for k in range(1, L):
                check(ps[k] ** 2 >= ps[k - 1] * ps[k + 1],
                      f"[A2] log-concave L={L} d={d} k={k}")

    # [A3] M1 bound checked exactly on small L (sufficient rational
    # certificate: |a_d|^1000 <= 2^1000 (600/1631)^L implies
    # |a_d| <= 2 e^{-L/1000} since 600/1631 <= e^{-1}).
    for L in range(2, 25):
        for d in range(L + 1):
            a, _ = am_pair(L, d)
            check(a.numerator ** 1000 * pow(1631, L)
                  <= pow(2, 1000) * pow(600, L) * a.denominator ** 1000,
                  f"[A3] M1 small-L L={L} d={d}")

    # [A4] lr-order boundary: 20*(K_L+1) <= L-d+1 holds for L >= 106,
    # d <= L/50 (exact anchor at L = 106 plus the prose algebra).
    check(Fr(2, 100) * 106 <= Fr(2, 10) * 106 - 19, "[A4] lr boundary")
    # P_d(K+1) <= P_0(K+1) at the repaired range start.
    for L in range(106, 131):
        K = L // 25
        p0 = pmf_point(L, 0, K + 1)
        for d in range(1, L // 50 + 1):
            check(pmf_point(L, d, K + 1) <= p0,
                  f"[A4] pmf order L={L} d={d}")
    # ... and its documented failure at small L (why the note's
    # unqualified sentence was wrong).
    check(pmf_point(50, 1, 3) > pmf_point(50, 0, 3),
          "[A4] pmf order fails small-L")


# ---------------------------------------------------------------- [B]
def block_B():
    # [B0] spectra and K = L+2 for the witness.
    for L in range(4, 13):
        S, g = two_run(L)
        cs, cg = spectrum_counts(S, L), spectrum_counts(g, L)
        check(len(cg) == L + 2, f"[B0] K=L+2 L={L}")
        u = Fr(1, 2 * L + 12)
        both = set(cs) | set(cg)
        for w in both:
            diff = Fr(cg.get(w, 0), 2 * L + 12) - Fr(cs.get(w, 0), L + 6)
            if w == "A" * L:
                check(diff == u, f"[B0] A^L L={L}")
            elif w == "C" + "A" * (L - 2) + "C":
                check(diff == u, f"[B0] CAC L={L}")
            elif w in ("C" + "A" * (L - 1), "A" * (L - 1) + "C"):
                check(diff == -u, f"[B0] single C L={L}")
            else:
                check(diff == 0, f"[B0] middle L={L}")

    # [B1] corrected oracle gains L = 4..10.
    gains = []
    for L in range(4, 11):
        S, g = two_run(L)
        W, Delta, M, phig, phiS = family_data(S, g, L)
        for w in W:
            check(M[(w, w)] >= 0, f"[B1] var>=0 L={L}")
        c = gauss_jordan(M, Delta, W)
        check(c is not None, f"[B1] solve L={L}")
        snr_or = sum(Delta[w] * c[w] for w in W)
        snr_diag = max(Delta[w] ** 2 / M[(w, w)] for w in W)
        gains.append(snr_or / snr_diag)
        check(snr_or > 0 and snr_diag > 0, f"[B1] positive L={L}")
        check(snr_or / snr_diag <= Fr(14, 10), f"[B1] gain<=1.4 L={L}")
        one_sum = sum(M[(w, wp)] for w in W for wp in W)
        check(one_sum > 0, f"[B1] avg var L={L}")
        check(sum(Delta[w] for w in W) ** 2 / one_sum <= snr_or,
              f"[B1] avg<=oracle L={L}")
        tr = sum(M[(w, w)] for w in W)
        tr2 = sum(M[(w, wp)] ** 2 for w in W for wp in W)
        check(Fr(157, 100) <= tr ** 2 / tr2 <= Fr(165, 100),
              f"[B1] participation in [1.57,1.65] L={L}")
    shown = ["1.341", "1.352", "1.353", "1.348", "1.339", "1.328",
             "1.316"]
    for i, sval in enumerate(shown):
        check(abs(gains[i] - Fr(sval)) <= Fr(1, 2000),
              f"[B1] gain table L={4+i}")
    # peak at L = 6, nonincreasing from L = 6 on (5 checks).
    check(gains[1] <= gains[2], "[B1] peak at L=6")
    for i in range(2, len(gains) - 1):
        check(gains[i + 1] <= gains[i], "[B1] nonincreasing from L=6")

    # [B2] L = 10 display row and derived claims.
    L = 10
    S, g = two_run(L)
    W, Delta, M, phig, phiS = family_data(S, g, L)
    rows = {"AAAAAAAAAA": ("0.028586", "0.253161"),
            "AAAAAAAAAC": ("-0.028586", "0.212684"),
            "CAAAAAAAAA": ("-0.028586", "0.212684"),
            "CAAAAAAAAC": ("0.028586", "0.055317")}
    for w, (ds, vs) in rows.items():
        check(abs(Delta[w] - Fr(ds)) <= Fr(1, 10 ** 6),
              f"[B2] Delta L=10 {w}")
        check(abs(M[(w, w)] - Fr(vs)) <= Fr(1, 10 ** 6),
              f"[B2] Var L=10 {w}")
    mids = [w for w in W if w not in rows]
    check(len(mids) == 8, "[B2] eight middle windows")
    for w in mids:
        check(abs(Delta[w] + Fr("0.018693")) <= Fr(1, 10 ** 6),
              f"[B2] middle Delta {w}")
        check(abs(M[(w, w)] - Fr("0.207912")) <= Fr(1, 10 ** 6),
              f"[B2] middle Var {w}")
    check(Fr(65, 100) <= abs(Delta[mids[0]]) / abs(Delta["AAAAAAAAAA"])
          <= Fr(66, 100), "[B2] middle/extreme ratio")
    c = gauss_jordan(M, Delta, W)
    snr_or = sum(Delta[w] * c[w] for w in W)
    one_sum = sum(M[(w, wp)] for w in W for wp in W)
    snr_avg = sum(Delta[w] for w in W) ** 2 / one_sum
    check(snr_or / snr_avg >= 13, "[B2] far average 13.5x worse")
    check(abs(snr_or - Fr("0.019442")) <= Fr(2, 10 ** 6),
          "[B2] oracle SNR value")
    check(abs(snr_avg - Fr("0.001436")) <= Fr(2, 10 ** 6),
          "[B2] far-average SNR value")
    prefix = ["0.003228", "0.004692", "0.004823", "0.017773",
              "0.018628", "0.018959", "0.019134", "0.019242",
              "0.019316", "0.019369", "0.019410", "0.019442"]
    order = sorted(W, key=lambda w: (-abs(Delta[w]), w))
    prev = None
    pvals = []
    for j in range(1, len(W) + 1):
        sub = order[:j]
        cs = gauss_jordan({(w, wp): M[(w, wp)] for w in sub for wp in sub},
                          {w: Delta[w] for w in sub}, sub)
        check(cs is not None, f"[B2] prefix solve j={j}")
        val = sum(Delta[w] * cs[w] for w in sub)
        pvals.append(val)
        if prev is not None:
            check(val >= prev, f"[B2] prefix monotone j={j}")
        prev = val
    for j, sval in enumerate(prefix, 1):
        check(abs(pvals[j - 1] - Fr(sval)) <= Fr(2, 10 ** 6),
              f"[B2] prefix value j={j}")
    check(abs(prev - snr_or) <= Fr(0), "[B2] full prefix = oracle")

    # [B3] (H-cov) instances L = 4..12 (normalized matrix).
    for L in range(4, 13):
        S, g = two_run(L)
        W, Delta, M, phig, phiS = family_data(S, g, L)
        sh = Fr(1, 24 * L)
        mat = [[M[(w, wp)] - (sh if w == wp else Fr(0))
                for wp in W] for w in W]
        pivs = ldl_pivots(mat)
        check(all(p > 0 for p in pivs), f"[B3] H-cov PSD L={L}")


# ---------------------------------------------------------------- [C]
def block_C():
    for L, gs in ((4, "2.399"), (5, "4.981")):
        S, g = "AACACC", "AACCAC"
        W, Delta, M, phig, phiS = family_data(S, g, L)
        for w in W:
            check(M[(w, w)] >= 0, f"[C] var>=0 L={L}")
        c = gauss_jordan(M, Delta, W)
        check(c is not None, f"[C] solve L={L}")
        snr_or = sum(Delta[w] * c[w] for w in W)
        snr_diag = max(Delta[w] ** 2 / M[(w, w)] for w in W)
        check(snr_or > 0, f"[C] positive L={L}")
        check(snr_or / snr_diag <= Fr(5), f"[C] gain<=5 L={L}")
        check(abs(snr_or / snr_diag - Fr(gs)) <= Fr(2, 1000),
              f"[C] gain value L={L}")


# ---------------------------------------------------------------- [D]
def polymul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def polysub_shift(p, m0):
    """Coefficients of P(M) at M = m0 + t given coefficients at M."""
    out = [Fr(0)] * len(p)
    power = [Fr(1)]
    for i, c in enumerate(p):
        if i > 0:
            power = polymul(power, [Fr(m0), Fr(1)])
        for j, tc in enumerate(power):
            out[j] += c * tc
    return out


def ratio_AB(r):
    num = [Fr(1)]
    for i in range(25):
        num = polymul(num, [Fr(r - i), Fr(25)])
    den = [Fr(1), Fr(1)]
    for i in range(24):
        den = polymul(den, [Fr(r - 1 - i), Fr(24)])
    return [c * Fr(1, 20) * Fr(19, 20) ** 24 for c in num], den


def block_D():
    # 25-step ratio bounds, fresh polynomial code.
    for r in range(25):
        num, den = ratio_AB(r)
        up = [Fr(975, 1000) * b - a for a, b in zip(num, den)]
        check(all(x >= 0 for x in polysub_shift(up, 2)),
              f"[D] R<=0.975 residue {r}")
        lo = [a - Fr(966, 1000) * b for a, b in zip(num, den)]
        check(all(x >= 0 for x in polysub_shift(lo, 120)),
              f"[D] R>=0.966 residue {r}")
    # valid upper power link (e <= 1631/600).
    check(pow(975, 240) * pow(600, 6) <= pow(1631, 6) * pow(1000, 240),
          "[D] 0.975^240<=(600/1631)^6")
    # repaired lower power link: (500/483)^22 <= 65/24 <= e.
    check(pow(500, 22) * 24 <= 65 * pow(483, 22),
          "[D] (500/483)^22<=65/24")
    # e >= 65/24 from the first five Taylor terms.
    e4 = Fr(1) + Fr(1) + Fr(1, 2) + Fr(1, 6) + Fr(1, 24)
    check(e4 == Fr(65, 24), "[D] e>=65/24")
    # upper base L = 2..74 (uses 600/1631 <= e^{-1}, valid).
    for L in range(2, 75):
        P = pmf_point(L, 0, L // 25 + 1)
        check(P.numerator ** 1000 * pow(1631, L)
              <= pow(600, L) * P.denominator ** 1000,
              f"[D] upper base L={L}")
    # repaired lower base L = 10000..10024 via (24/65).
    for L in range(10000, 10025):
        P = pmf_point(L, 0, 401)
        check(L // 25 + 1 == 401, f"[D] k=401 L={L}")
        check(P ** 11 >= Fr(24, 65) ** (L // 50),
              f"[D] lower base L={L}")
    # corrected Chernoff constant (m = 103/1500).
    m = Fr(103, 1500)
    x = Fr(403, 10000) + Fr(1, 600)
    check((m - x) ** 2 >= Fr(1, 250) * 2 * m, "[D] Chernoff constant")
    # ln 59 >= 4 and 1 <= 2 e^{-693/1000}.
    check(pow(1631, 4) <= 59 * pow(600, 4), "[D] ln59>=4")
    check(pow(1631, 693) <= pow(2, 1000) * pow(600, 693),
          "[D] small-L cap")


# ---------------------------------------------------------------- [E]
def block_E():
    # n_L at C0 = 1 (the slice the note's M3/M4 use).
    for L in (10, 100, 1000, 10000):
        nL = 4 * (2 * L + 12) ** 4 * (2 * L + 15)
        check(nL <= 5121 * L ** 5, f"[E] n_L bound L={L}")
    # M3: tight constant 5121*256 = 1310976 and the stated 5242880.
    L1 = 600000
    X = Fr(1310976) * Fr(L1) ** 6
    check(X ** 11 * pow(600, 1200) <= pow(1631, 1200),
          "[E] M3 tight threshold")
    Xs = Fr(5242880) * Fr(L1) ** 6
    check(Xs ** 11 * pow(600, 1200) <= pow(1631, 1200),
          "[E] M3 stated threshold")
    check(Fr(600001, 600000) ** 5500 <= Fr(65, 24), "[E] M3 step")
    # M4 threshold and step.
    L = 100000
    Y = Fr(3932928) * Fr(L) ** 7
    check(Y ** 500 * pow(600, 100000) <= pow(1631, 100000),
          "[E] M4 threshold")
    check(Fr(100001, 100000) ** 500 <= Fr(65, 24), "[E] M4 step")
    # variance chain.
    check(Fr(86 * L) ** 5500 <= Fr(65, 24) ** L, "[E] variance constant")
    check(Fr(100001, 100000) ** 5500 <= Fr(65, 24), "[E] variance step")
    check(Fr(86) >= Fr(128 * (2 * L + 12), 3 * (L - 2)),
          "[E] variance reduction")
    # regime far above the obstruction thresholds.
    check(Fr(163872) * 5040 * pow(1250, 7) >= 10 ** 30,
          "[E] regime bound")


# ---------------------------------------------------------------- [F]
def block_F():
    import pathlib
    import re
    raw = (pathlib.Path(__file__).resolve().parent
           / "lemmaw-multi-506.md").read_text()
    note = re.sub(r"\s+", " ", raw)
    for phrase in [
            "O7 stays **OPEN**",
            "E27 keeps its label",
            "epsilon = 1/20",
            "No general lower bound is claimed",
            "used only as context",
            "(6.1)",
            "nonlinear conjunction",
            "At its own `B = h`",
            "verified finite",
            "open** in general",
    ]:
        check(phrase in note, f"[F] scope pin: {phrase[:24]!r}")
    check("milestone completion" in note and "claims no milestone completion"
          in note, "[F] no completion claim")


# ---------------------------------------------------------------- [G]
def block_G():
    # Two 2-atom laws, equal means, equal variances, yet the interval
    # [0,1] separates them 29/32 vs 0.  Hence n Delta^2/Var < 1 alone
    # never rules out a threshold test (supports R-AUD3/R-AUD4).
    t, u = Fr(0), Fr(1)
    g_atoms = [(t + u, Fr(29, 32)), (t - Fr(29, 3) * u, Fr(3, 32))]
    s_atoms = [(t - u, Fr(29, 32)), (t + Fr(29, 3) * u, Fr(3, 32))]
    mg = sum(v * p for v, p in g_atoms)
    ms = sum(v * p for v, p in s_atoms)
    vg = sum((v - mg) ** 2 * p for v, p in g_atoms)
    vs = sum((v - ms) ** 2 * p for v, p in s_atoms)
    check(mg == ms, "[G] equal means")
    check(vg == vs and vg > 0, "[G] equal nonzero variances")
    pg = sum(p for v, p in g_atoms if t <= v <= t + u)
    ps = sum(p for v, p in s_atoms if t <= v <= t + u)
    check(pg >= Fr(7, 8) and ps <= Fr(1, 8), "[G] interval separates")
    check(mg == ms and (mg - ms) ** 2 / vg == 0, "[G] SNR is 0")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"OK ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
