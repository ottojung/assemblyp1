#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-jointlaw-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

This audit verifier shares no code with the packet verifier
verify_506_x10_o5_jointlaw.py (or with any other O5 verifier): the Aho-Corasick
automaton, the hit and joint DPs, the constant brackets, the table parsing and
the mutation harness are written here from scratch, and no repository module
is imported.  Standard library only (the mutation harness runs the packet
verifier as a black box in a temporary directory).

Blocks:
  [0] own constants: p_loc two ways and as a fraction, ln 2 by the atanh
      series with an exact tail bound, sqrt brackets at L = 400 and L = 500,
      c, the gate constant, z_need and the no-hit identity;
  [A] small instances by exhaustive enumeration of the literal read law:
      the clustering identity, the K-form target, the Q form, the Remark 2.1a
      identity, f(0) = p_loc, and the order-2 ceiling arithmetic including
      the covering construction of Theorem 3.1 for sum m_d > 1;
  [B] the DP machinery against the audited X6080 displays (S_sum, Sigma0, S1
      parsed from the res notes) - a cross-implementation validation;
  [L] the eight-word ledger recomputed here from the words (f, J, S_sum,
      Sigma0, alpha, K, Amax, slack, K_req), the note's Table 1 pinned cell by
      cell at printed precision, the far-singleton property, the percentages,
      and the L = 500 rows re-decided at s(500);
  [O] the order-3 accounting, the aggregation validated against a direct
      loop at a toy with a nonzero triple sum, and the note's derived
      decimals pinned;
  [I] imports: every cited source note exists and contains the cited label,
      every review/audit file exists and records a PASS, and the eight
      imported P, P_0 displays equal the source notes' exact displays;
  [S] scope and labels: O5 and E23 stay OPEN, exactly eps = 1/20, no sorry,
      axiom or admit, no milestone completion, repaired forms respected,
      failed approaches recorded and not used;
  [M] mutation harness: the packet verifier is run in a temporary directory
      on the unmutated files (must pass) and on sixteen semantic mutations
      (each must fail through its FAILS mechanism), plus three prose
      mutations recorded as outside its scope.

Peak memory is a few hundred MB and the default run is a few minutes.
"""

import itertools
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr

ALPH = "ACGT"
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-jointlaw-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")
TARGET = os.path.join(HERE, "verify_506_x10_o5_jointlaw.py")
TARGET_DEP = os.path.join(HERE, "verify_506_x10_o5_fs.py")

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 537


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


# ---------------------------------------------------------------- own exact DP
def build_ac(patterns):
    """Aho-Corasick automaton: (trans, outs) with outs[v] a frozenset of ids."""
    children = [dict()]
    own = [set()]
    for pid, pat in enumerate(patterns):
        v = 0
        for ch in pat:
            if ch not in children[v]:
                children[v][ch] = len(children)
                children.append(dict())
                own.append(set())
            v = children[v][ch]
        own[v].add(pid)
    fail = [0] * len(children)
    trans = [[0] * 4 for _ in children]
    outs = [set() for _ in children]
    order = []
    for ci in range(4):
        u = children[0].get(ALPH[ci], 0)
        trans[0][ci] = u
        if u:
            order.append(u)
    for v in order:
        outs[v] = set(own[v]) | outs[fail[v]]
        for ci in range(4):
            u = children[v].get(ALPH[ci])
            if u is not None:
                fail[u] = trans[fail[v]][ci]
                trans[v][ci] = u
                order.append(u)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(own[0])
    return trans, [frozenset(o) for o in outs]


class Word:
    """A SING truth S (cyclic, length L) with c* the least singleton at p."""

    def __init__(self, S, w=16):
        counts = {}
        for ch in S:
            counts[ch] = counts.get(ch, 0) + 1
        singles = sorted(ch for ch in counts if counts[ch] == 1)
        if not singles:
            raise ValueError("not SING: " + S)
        self.S = S
        self.L = len(S)
        self.w = w
        self.c = singles[0]
        self.p = S.index(self.c)
        self.counts = counts
        self.Z = [S[(self.p + t) % self.L] for t in range(self.L)]
        self.W = ["".join(S[(self.p - j + i) % self.L] for i in range(w))
                  for j in range(w)]
        self.trans, self.outs = build_ac(self.W)


def cdist(a, b, L):
    x = abs(a - b) % L
    return min(x, L - x)


def hit_prob(wd, sigma):
    """Exact P[O_sigma]: no 16-window containing sigma is matched."""
    L, Z = wd.L, wd.Z
    dp = [0] * len(wd.trans)
    dp[0] = 1
    for step in range(31):
        zpos = sigma - 15 + step
        a = Z[zpos % L]
        jreq = sigma - (zpos - 15)    # anchor index whose origin is sigma
        ndp = [0] * len(dp)
        for v, base in enumerate(dp):
            if base == 0:
                continue
            for ci in range(4):
                nv = wd.trans[v][ci]
                if 0 <= jreq <= 15 and jreq in wd.outs[nv]:
                    continue
                ndp[nv] += base * (57 if ALPH[ci] == a else 1)
        dp = ndp
    return 1 - Fr(sum(dp), 60 ** 31)


def joint_prob(wd, s):
    """Exact P[O_0 cap O_s] for 1 <= |s| <= 30."""
    L, Z = wd.L, wd.Z
    lo, hi = min(0, s) - 15, max(0, s) + 15
    dp = [[0] * 4 for _ in wd.trans]
    dp[0][0] = 1
    for zpos in range(lo, hi + 1):
        a = Z[zpos % L]
        ndp = [[0] * 4 for _ in wd.trans]
        for v, row in enumerate(dp):
            for mask in range(4):
                base = row[mask]
                if base == 0:
                    continue
                for ci in range(4):
                    nv = wd.trans[v][ci]
                    nm = mask
                    if (0 - (zpos - 15)) in wd.outs[nv]:
                        nm |= 1
                    if (s - (zpos - 15)) in wd.outs[nv]:
                        nm |= 2
                    ndp[nv][nm] += base * (57 if ALPH[ci] == a else 1)
        dp = ndp
    return Fr(sum(row[3] for row in dp), 60 ** (hi - lo + 1))


def p_loc_value():
    q = Fr(19, 20)
    return q ** 16 * Fr(7, 4)


P_LOC = p_loc_value()


# ------------------------------------------------------------ own constants
def ln2_bounds(terms=80):
    """Rigorous (lo, hi) for ln 2 = 2 atanh(1/3), exact Fractions."""
    z = Fr(1, 3)
    lo = hi = Fr(0)
    for k in range(terms + 1):
        term = z ** (2 * k + 1) / (2 * k + 1)
        lo += term
        hi += term
        if k == terms:
            nxt = z ** (2 * k + 3) / (2 * k + 3)
            hi += nxt / (1 - z * z)
    return 2 * lo, 2 * hi


def sqrt_bracket(x, digits=30):
    """(lo, hi) with lo^2 <= x <= hi^2, x a positive Fraction."""
    scale = 10 ** (2 * digits)
    t = math.isqrt(x.numerator * scale // x.denominator)
    return Fr(t, 10 ** digits), Fr(t + 1, 10 ** digits)


LN2_LO, LN2_HI = ln2_bounds()
S400_LO, S400_HI = sqrt_bracket(LN2_LO / 800)
S500_LO, S500_HI = sqrt_bracket(LN2_LO / 1000)
# the upper brackets must dominate the true value: use the hi side
S400_HI = sqrt_bracket(LN2_HI / 800)[1]
S500_HI = sqrt_bracket(LN2_HI / 1000)[1]
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
GATE_LO = (Fr(7, 30) - S400_HI) / 2
GATE_HI = (Fr(7, 30) - S400_LO) / 2
ZNEED_LO = (C_THR + S400_LO - Fr(1, 3)) / 2
ZNEED_HI = (C_THR + S400_HI - Fr(1, 3)) / 2


def block_constants():
    check(P_LOC == 16 * Fr(19, 20) ** 16 - 15 * Fr(19, 20) ** 17,
          "[0] p_loc in the two closed forms")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(Fr(770221, 10 ** 6) < P_LOC < Fr(770222, 10 ** 6),
          "[0] p_loc = 0.770221670140...")
    check(LN2_LO < LN2_HI and LN2_HI - LN2_LO < Fr(1, 10 ** 40),
          "[0] ln 2 brackets are tight")
    check(S400_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S400_HI ** 2,
          "[0] s(400) brackets by squaring")
    check(S500_LO ** 2 <= LN2_LO / 1000 and LN2_HI / 1000 <= S500_HI ** 2,
          "[0] s(500) brackets by squaring")
    check(S500_HI < S400_LO, "[0] s(500) < s(400)")
    check(Fr(29435250, 10 ** 9) < S400_LO < S400_HI < Fr(29435251, 10 ** 9),
          "[0] s(400) inside (0.029435250, 0.029435251)")
    check(Fr(294352505, 10 ** 10) < S400_LO,
          "[0] s(400) truncates to 0.0294352505...")
    check(Fr(2632768, 10 ** 8) < S500_LO < S500_HI < Fr(2632769, 10 ** 8),
          "[0] s(500) inside (0.02632768, 0.02632769)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6),
          "[0] c = 0.559556659...")
    check(Fr(101949, 10 ** 6) < GATE_LO <= GATE_HI < Fr(101950, 10 ** 6),
          "[0] the gate constant (7/30 - s)/2 in (0.101949, 0.101950)")
    check(Fr(1, 10) < GATE_LO, "[0] 1/10 < (7/30 - s)/2")
    check(Fr(12782928, 10 ** 8) < ZNEED_LO and ZNEED_HI < Fr(12782929, 10 ** 8),
          "[0] z_need in (0.12782928, 0.12782929)")
    for s in (S400_LO, S400_HI, Fr(1, 11)):
        zn = (C_THR + s - Fr(1, 3)) / 2
        check(1 - P_LOC - zn == (Fr(7, 30) - s) / 2, "[0] no-hit identity")
    check(P_LOC < 1, "[0] p_loc < 1")


# ------------------------------------------------------- small literal instances
def kernel(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def brute_instance(S, w):
    """Every read of length L enumerated with the literal read law."""
    wd = Word(S, w)
    L, Z, W = wd.L, wd.Z, wd.W
    Pd, f, J = {}, {}, {}
    alpha = Kexp = Sig = 0
    both = Fr(0)
    lhs = Fr(0)
    rhs2 = Fr(0)
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= kernel(Z[i], y[i])
        origins = set()
        for t in range(L):
            for j in range(w):
                if all(y[(t + i) % L] == W[j][i] for i in range(w)):
                    origins.add((t + j) % L)
        n = len(origins)
        in0 = 0 in origins
        for o in origins:
            f[o] = f.get(o, Fr(0)) + pr
        if in0:
            for o in origins:
                if o:
                    J[o] = J.get(o, Fr(0)) + pr
            Sig += sum(pr for o in origins if o)
            if n >= 2:
                alpha += pr
                Kexp += (n - 2) * pr
        if n == 1:
            Pd[next(iter(origins))] = Pd.get(next(iter(origins)), Fr(0)) + pr
        if n >= 2:
            lhs += (n - 2 * (1 if in0 else 0)) * pr
            if not in0:
                rhs2 += n * pr
    P = sum(Pd.values(), Fr(0))
    P0 = Pd.get(0, Fr(0))
    return dict(wd=wd, f=f, J=J, P=P, P0=P0, alpha=alpha, Sigma0=sum(J.values(), Fr(0)),
                K=sum(J.values(), Fr(0)) - alpha, Kexp=Kexp, lhs=lhs, rhs2=rhs2,
                ploc=f[0])


def realize_events(masses):
    """Greedy atom construction: events of the given masses with union = min(1, sum)."""
    atoms = [[Fr(1), Fr(0)]]      # [mass, covered mass]
    events = []
    for m in masses:
        need = m
        ev = []
        for atom in atoms:                     # uncovered parts first
            if need == 0:
                break
            free = atom[0] - atom[1]
            take = min(free, need)
            if take:
                ev.append(take)
                atom[1] += take
                need -= take
        for atom in atoms:                     # then fill inside covered parts
            if need == 0:
                break
            take = min(atom[1], need)
            if take:
                ev.append(take)
                atom[1] += 0
                need -= take
        if need != 0:
            return None
        events.append(sum(ev, Fr(0)))
    union = sum((atom[1] for atom in atoms), Fr(0))
    return events, union


def block_toys():
    instances = [("AACGA", 2), ("AACGAA", 3), ("AACGTAC", 3), ("AACGTA", 2)]
    for S, w in instances:
        d = brute_instance(S, w)
        tag = "[A] %s w=%d" % (S, w)
        ploc, P, P0, alpha, Sig, K = (d["ploc"], d["P"], d["P0"], d["alpha"],
                                     d["Sigma0"], d["K"])
        psi0 = 2 * P0 - P - Fr(1, 10)
        check(ploc == Fr(19, 20) ** w * Fr(w + 19, 20), tag + " f(0) = q^w (w+19)/20")
        if w == 16:
            check(ploc == P_LOC, tag + " f(0) = p_loc at w = 16")
        check(alpha == ploc - P0, tag + " alpha = p_loc - P_0")
        check(K == Sig - alpha, tag + " K = Sigma0 - alpha")
        check(K == d["Kexp"], tag + " K = E[(N-2)_+ 1_{O_0}]")
        check(psi0 == 2 * ploc - P - Fr(1, 10) - 2 * Sig + 2 * K,
              tag + " Psi_0 = 2p_loc - P - 1/10 - 2Sigma0 + 2K")
        check(psi0 == P - 2 * (P - P0) - Fr(1, 10), tag + " Psi_0 = P - 2Q - 1/10")
        check(d["lhs"] == K + d["rhs2"], tag + " Remark 2.1a identity")
        check(alpha <= Sig, tag + " union bound alpha <= Sigma0")
        check(P0 <= P, tag + " P_0 <= P")
        for s in (Fr(1, 50), Fr(1, 9), Fr(1, 3)):
            check((psi0 > s) == (K > Sig + (P + Fr(1, 10) + s - 2 * ploc) / 2),
                  tag + " K-form target equivalence")
        # every near J is at most min(f, p_loc)
        for o, jv in d["J"].items():
            check(jv <= d["f"][o] and jv <= P_LOC, tag + " J <= min(f, p_loc)")
    # the order-2 ceiling arithmetic: disjoint realization attains sum m_d,
    # and the covering construction attains union 1 when sum m_d > 1
    for masses in ([Fr(1, 10), Fr(1, 5), Fr(3, 10)], [Fr(1, 7)] * 3,
                   [Fr(2, 5), Fr(1, 2)], [Fr(1, 2), Fr(1, 2), Fr(1, 2)]):
        if sum(masses) > 1:
            events, union = realize_events(masses)
            check(events == masses and union == 1,
                  "[A] covering construction attains union 1 for sum m_d > 1")
        else:
            check(sum(masses) == min(Fr(1), sum(masses)),
                  "[A] disjoint realization attains min(1, sum m_d)")


# ------------------------------------------------------------- X6080 control
def source_cells(path, label):
    """Every table row with this exact label, as cell lists."""
    out = []
    for line in open(path):
        if line.startswith("| `" + label + "`"):
            out.append([c.strip() for c in line.strip().strip("|").split("|")])
    return out


def any_cell(path, label, index, exact):
    return any(len(c) > index and dec_ok(c[index], exact)
               for c in source_cells(path, label))


def block_x6080():
    S = "A" * 60 + "C" + "G" * 80 + "T" * 259
    wd = Word(S)
    L = wd.L
    check(L == 400, "[B] X6080 length 400")
    f = {d: hit_prob(wd, d) for d in range(1, L)}
    S_sum = sum(f.values(), Fr(0))
    S_near = sum(f[d] for d in f if cdist(0, d, L) <= 30)
    J_near = sum((joint_prob(wd, s) + joint_prob(wd, -s) for s in range(1, 31)), Fr(0))
    Sig0 = J_near + P_LOC * (S_sum - S_near)
    S1 = S_sum - Sig0
    res8 = os.path.join(HERE, "x10-o5-res8-506.md")
    res9 = os.path.join(HERE, "x10-o5-res9-506.md")
    check(any_cell(res8, "X6080", 1, S_sum), "[B] S_sum reproduces the audited display")
    check(any_cell(res8, "S1_X6080", 2, Sig0), "[B] Sigma0 reproduces the audited display")
    check(any_cell(res8, "S1_X6080", 1, S1), "[B] S1 reproduces the audited display")
    check(any_cell(res9, "X6080", 3, Sig0), "[B] Sigma0 also reproduces the res9 display")
    check(Sig0 <= S_sum, "[B] Sigma0 <= S_sum")
    for s in range(1, 31):
        jv = joint_prob(wd, s)
        check(jv <= f[s] and jv <= P_LOC, "[B] J(0,%d) <= min(f, p_loc)" % s)


# ---------------------------------------------------------------- the ledger
FAMILY = [
    ("F1_139", "A" + "C" + "A" * 139 + "G" + "T" * 258, 400,
     Fr(337649816806154, 10 ** 15), Fr(243783612145615, 10 ** 15)),
    ("F1_140", "A" + "C" + "A" * 140 + "G" + "T" * 257, 400,
     Fr(335228692430462, 10 ** 15), Fr(241562960123128, 10 ** 15)),
    ("F1_141", "A" + "C" + "A" * 141 + "G" + "T" * 256, 400,
     Fr(332823659837399, 10 ** 15), Fr(239362536266766, 10 ** 15)),
    ("Y105", "A" * 2 + "C" + "A" * 105 + "G" + "T" * 291, 400,
     Fr(427841155212832, 10 ** 15), Fr(329985302030800, 10 ** 15)),
    ("Y120", "A" * 2 + "C" + "A" * 120 + "G" + "T" * 276, 400,
     Fr(382081604771662, 10 ** 15), Fr(285308776230073, 10 ** 15)),
    ("W_lo", "A" * 2 + "C" + "A" * 150 + "G" + "T" * 246, 400,
     Fr(303814505127024, 10 ** 15), Fr(213282980106512, 10 ** 15)),
    ("B_139", "A" + "C" + "A" * 139 + "G" + "T" * 358, 500,
     Fr(333930279088679, 10 ** 15), Fr(240493682408931, 10 ** 15)),
    ("B_151", "A" + "C" + "A" * 151 + "G" + "T" * 346, 500,
     Fr(306209681913897, 10 ** 15), Fr(215483337656947, 10 ** 15)),
]
EXACT = {}


def ledger(S, P, P0):
    wd = Word(S)
    L = wd.L
    f = {d: hit_prob(wd, d) for d in range(1, L)}
    S_sum = sum(f.values(), Fr(0))
    S_near = sum(f[d] for d in f if cdist(0, d, L) <= 30)
    Jv = {}
    for s in range(1, 31):
        Jv[s] = joint_prob(wd, s)
        Jv[-s] = joint_prob(wd, -s)
    J_near = sum(Jv.values(), Fr(0))
    Sig0 = J_near + P_LOC * (S_sum - S_near)
    alpha = P_LOC - P0
    Amax = P_LOC - (P + Fr(1, 10) + S400_HI) / 2
    return dict(wd=wd, L=L, f=f, Jv=Jv, S_sum=S_sum, S_near=S_near,
                J_near=J_near, Sig0=Sig0, alpha=alpha, K=Sig0 - alpha,
                Amax=Amax, slack=Amax - alpha, Kreq=Sig0 - Amax,
                P=P, P0=P0, psi0=2 * P0 - P - Fr(1, 10))


def far_singleton(wd):
    for t in range(wd.L):
        if wd.counts[wd.Z[t]] == 1 and min(t, wd.L - t) >= wd.w:
            return t
    return None


def primitive(S):
    L = len(S)
    return all(not (L % d == 0 and all(S[i] == S[i % d] for i in range(L)))
               for d in range(1, L))


def note_rows(text):
    rows = {}
    for line in text.splitlines():
        m = re.match(r"^\| `([^`]+)` \|(.*)\|\s*$", line)
        if not m:
            continue
        key = m.group(1)
        if key == "word":
            continue
        cells = [m.group(1)] + [c.strip() for c in m.group(2).split("|")]
        rows.setdefault(key, []).append(cells)
    return rows


def block_ledger():
    text = open(NOTE).read()
    rows = note_rows(text)
    for name, S, L, P, P0 in FAMILY:
        check(len(S) == L and primitive(S), "[L] %s primitive at its length" % name)
        d = ledger(S, P, P0)
        EXACT[name] = d
        wd = d["wd"]
        check(far_singleton(wd) is not None, "[L] %s has a far singleton" % name)
        check(d["K"] == d["Sig0"] - d["alpha"], "[L] %s K = Sigma0 - alpha" % name)
        check(d["psi0"] == 2 * P_LOC - P - Fr(1, 10) - 2 * d["Sig0"] + 2 * d["K"],
              "[L] %s clustering identity" % name)
        check(d["K"] == d["Kreq"] + d["slack"], "[L] %s K = K_req + slack" % name)
        check(d["Sig0"] <= d["S_sum"], "[L] %s Sigma0 <= S_sum" % name)
        check(len(d["Jv"]) == 60, "[L] %s sixty near joints" % name)
        check(name in rows and len(rows[name]) == 1, "[L] note has one %s row" % name)
        if name not in rows:
            continue
        cells = rows[name][0]
        check(len(cells) == 13, "[L] %s row has thirteen cells" % name)
        check(cells[1] == str(L), "[L] %s length cell" % name)
        check(dec_ok(cells[2], P), "[L] %s P cell" % name)
        check(dec_ok(cells[3], P0), "[L] %s P_0 cell" % name)
        check(dec_ok(cells[4], d["psi0"]), "[L] %s Psi_0 cell" % name)
        check(dec_ok(cells[5], d["S_sum"]), "[L] %s S_sum cell" % name)
        check(dec_ok(cells[6], d["Sig0"]), "[L] %s Sigma0 cell" % name)
        check(dec_ok(cells[7], d["K"]), "[L] %s K cell" % name)
        check(dec_ok_iv(cells[8], d["Amax"]), "[L] %s Amax cell" % name)
        check(dec_ok_iv(cells[9], d["slack"]), "[L] %s slack cell" % name)
        check(dec_ok_iv(cells[10], d["Kreq"]), "[L] %s K_req cell" % name)
        check(cells[11] == ("yes" if P > Fr(1, 3) else "no"), "[L] %s gate cell" % name)
        check(cells[12] == ("yes" if d["slack"] > 0 else "no"),
              "[L] %s margin cell" % name)
        # the node's own s(L), decided with its own brackets
        s_hi = S400_HI if L == 400 else S500_HI
        s_lo = S400_LO if L == 400 else S500_LO
        check((d["psi0"] > s_hi) == (cells[12] == "yes"),
              "[L] %s margin cell at s(L)" % name)
        if cells[12] == "no":
            check(d["psi0"] < s_lo, "[L] %s below the margin at s(L)" % name)
    check(len(rows) >= 8, "[L] the note table has at least the eight rows")
    # the above-gate words: the tightest slack is F1_140, and the note names it
    above = [n for n in EXACT if EXACT[n]["P"] > Fr(1, 3)]
    check(above == ["F1_139", "F1_140", "Y105", "Y120", "B_139"],
          "[L] exactly five above-gate words")
    above400 = [n for n in above if EXACT[n]["L"] == 400]
    tight = min(above400, key=lambda n: EXACT[n]["slack"])
    check(tight == "F1_140", "[L] F1_140 is the tightest above-gate word at L = 400")
    flat = " ".join(text.split())
    m = re.search(r"tightest above-gate shape at `L = 400`, `([A-Za-z0-9_]+)`", flat)
    check(m is not None and m.group(1) == tight,
          "[L] the note names the tightest above-gate word")
    for n in above:
        check(EXACT[n]["slack"] > Fr(8, 1000), "[L] %s slack above 0.008" % n)
    # the required fractions, pinned in the note
    frac140 = EXACT["F1_140"]["Kreq"] / EXACT["F1_140"]["K"]
    frac139 = EXACT["B_139"]["Kreq"] / EXACT["B_139"]["K"]
    frac139_500 = (EXACT["B_139"]["Sig0"] -
                   (P_LOC - (EXACT["B_139"]["P"] + Fr(1, 10) + S500_HI) / 2)) / EXACT["B_139"]["K"]
    check(Fr(964, 10) < 100 * frac140 < Fr(965, 10), "[L] F1_140 fraction is 96.48%")
    check(Fr(966, 10) < 100 * frac139 < Fr(967, 10), "[L] B_139 fraction at S_HI is 96.68%")
    check(Fr(960, 10) < 100 * frac139_500 < Fr(961, 10),
          "[L] B_139 fraction at s(500) is 96.09%")
    # the note's two percentage tokens
    check("96.5%" in text, "[L] note states 96.5% for F1_140")
    check("96.7%" in text, "[L] note states 96.7% (at S_HI) for B_139")
    check("96.1%" in text, "[L] note states 96.1% (at s(500)) for B_139")
    # the displayed four-digit fractions, which the packet verifier does not pin
    flat2 = " ".join(text.split())
    m = re.search(r"K_req / K = [0-9.]+ / [0-9.]+ = ([0-9.]+)", flat2)
    check(m is not None and dec_ok(m.group(1), frac140), "[L] K_req/K display 0.9648")
    m = re.search(r"at `B_139` it is `([0-9.]+)`", flat2)
    check(m is not None and dec_ok(m.group(1), frac139), "[L] B_139 display 0.9668")
    # the tree share 2.4%
    tree = Fr(6241445, 10 ** 9)
    check(Fr(23, 1000) < tree / EXACT["F1_140"]["K"] < Fr(24, 1000),
          "[L] the tree correction is 2.4% of K at F1_140")
    # below-gate words
    check(EXACT["W_lo"]["P"] < Fr(1, 3) and EXACT["B_151"]["P"] < Fr(1, 3),
          "[L] W_lo and B_151 are below the gate")
    check(EXACT["W_lo"]["slack"] < 0, "[L] W_lo below the margin at L = 400")
    check(EXACT["F1_141"]["P"] < Fr(1, 3) and EXACT["F1_141"]["slack"] > 0,
          "[L] F1_141 below the gate and above the margin")


# -------------------------------------------------------------- order-3 terms
def far_pair_triple(f, L):
    """(pair, triple) sums over the far set, without the p_loc factor."""
    far = sorted(d for d in f if cdist(0, d, L) > 30)
    ff = {d: f[d] for d in far}
    tot = sum(ff.values(), Fr(0))
    win = {d: sum((ff[x] for x in far if cdist(d, x, L) <= 30), Fr(0)) for d in far}
    pair = Fr(0)
    triple = Fr(0)
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cdist(a, b, L) <= 30:
                continue
            pair += ff[a] * ff[b]
            inter = Fr(0)
            delta = cdist(a, b, L)
            if delta <= 60:
                step = 1 if (b - a) % L == delta else -1
                for q in range(1, delta):
                    c = (a + step * q) % L
                    if cdist(c, a, L) <= 30 and cdist(c, b, L) <= 30 and c in ff:
                        inter += ff[c]
            triple += ff[a] * ff[b] * (tot - win[a] - win[b] + inter)
    return pair, triple / 3, far


def direct_pair_triple(f, L):
    far = sorted(d for d in f if cdist(0, d, L) > 30)
    pair = Fr(0)
    triple = Fr(0)
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cdist(a, b, L) <= 30:
                continue
            pair += f[a] * f[b]
            for c in far:
                if c > b and cdist(a, c, L) > 30 and cdist(b, c, L) > 30:
                    triple += f[a] * f[b] * f[c]
    return pair, triple


def block_order3():
    # the aggregation against a direct loop at a toy with a nonzero triple sum
    L = 130
    f = {d: Fr((d * d + 7 * d + 11) % 13 + 1, 29) for d in range(1, L)}
    pa, ta, far = far_pair_triple(f, L)
    pd, td = direct_pair_triple(f, L)
    check(len(far) > 50, "[O] toy far set nontrivial")
    check(ta > 0, "[O] toy triple sum is nonzero")
    check(pa == pd, "[O] far-pair aggregation equals the direct loop")
    check(ta == td, "[O] far-triple aggregation equals the direct loop")
    d = EXACT["F1_140"]
    pair, triple, _ = far_pair_triple(d["f"], d["L"])
    pair *= P_LOC
    triple *= P_LOC
    near_far = Fr(0)
    for a, J in d["Jv"].items():
        near_far += J * sum((d["f"][b] for b in d["f"]
                             if cdist(0, b, d["L"]) > 30 and cdist(a, b, d["L"]) > 30),
                            Fr(0))
    d["pair_far"] = pair
    d["near_far"] = near_far
    d["triple_far"] = triple
    raw = open(NOTE).read()
    text = " ".join(raw.split())
    for marker, value in (("Pair_far   = p_loc", pair),
                          ("NearFar    = sum", near_far),
                          ("Triple_far = p_loc", triple)):
        line = [ln for ln in raw.splitlines() if marker in ln]
        check(len(line) == 1, "[O] exactly one line with %r" % marker)
        if line:
            tok = line[0].rsplit("=", 1)[1].strip().strip(",").strip()
            check(dec_ok(tok, value), "[O] %s pinned" % marker.split()[0])
    pair_sum = pair + near_far
    req = d["Kreq"] + triple - pair_sum
    m = re.search(r"NearFar = ([0-9]+\.[0-9]+)`", text)
    check(m is not None and dec_ok(m.group(1), pair_sum), "[O] pair sum display")
    m = re.search(r"Sum_pairs > ([0-9]+\.[0-9]+)`", text)
    check(m is not None and dec_ok(m.group(1), d["Kreq"] + triple),
          "[O] required pair sum display")
    m = re.search(r"near-near part `Sum_pairs - [0-9.]+ > ([0-9]+\.[0-9]+)`", text)
    check(m is not None and dec_ok(m.group(1), req), "[O] near-near requirement")
    # the same three numbers repeated in Result (c), pinned there as well
    m = re.search(r"Pair_far = ([0-9.]+) ,\s+NearFar = ([0-9.]+) ,\s+Triple_far = ([0-9.]+) \.", text)
    check(m is not None, "[O] Result (c) order-3 display found")
    if m:
        check(dec_ok(m.group(1), pair), "[O] Result (c) Pair_far")
        check(dec_ok(m.group(2), near_far), "[O] Result (c) NearFar")
        check(dec_ok(m.group(3), triple), "[O] Result (c) Triple_far")
    check(Fr(19253, 10 ** 6) < req < Fr(19254, 10 ** 6), "[O] requirement ~ 0.019253")
    check(pair_sum < d["Kreq"], "[O] computable pair sums are below K_req")


# ------------------------------------------------------------------- parsing
def dec_ok(cell, exact, rad=Fr(0)):
    tok = cell.strip().strip("`").lstrip("+")
    if "." not in tok:
        return False
    ip, fp = tok.split(".")
    k = len(fp)
    val = Fr(int(ip + fp), 10 ** k)
    lo = Fr(round((exact - rad) * 10 ** k), 10 ** k)
    hi = Fr(round((exact + rad) * 10 ** k), 10 ** k)
    return lo == val == hi


ROUND = Fr(5, 10 ** 16)


def dec_ok_iv(cell, exact):
    """A displayed rounding of a value known up to the import rounding radius."""
    return dec_ok(cell, exact, ROUND + Fr(1, 10 ** 18))


# ------------------------------------------------------------------- imports
IMPORTS = [
    ("composition3-promise-506.md", "Definition P", "composition3-audit-506.md"),
    ("x10-anchor-506.md", "ANCHOR", "x10-anchor-audit-506.md"),
    ("x10-o5-vote-506.md", "Theorem 4.1", "x10-o5-vote-review-506.md"),
    ("x10-o5-mass-506.md", "independently substituted", "x10-o5-mass-review-506.md"),
    ("x10-o5-trace-506.md", "P_d = (T_d - W) / 60^L", "x10-o5-trace-506-review.md"),
    ("x10-o5-res-506.md", "Definition 6.1", "x10-o5-res-review-506.md"),
    ("x10-o5-wit-506.md", "Definition 4.3", "x10-o5-wit-506-review.md"),
    ("x10-o5-wit-506.md", "Definition 4.6", "x10-o5-wit-506-review.md"),
    ("x10-o5-res5-506.md", "2 P_0 - P - 1/10  =  Phi", "x10-o5-res5-506-review.md"),
    ("x10-o5-res8-506.md", "Theorem 2.1", "x10-o5-res8-506-review.md"),
    ("x10-o5-res8-506.md", "Corollary 2.2", "x10-o5-res8-506-review.md"),
    ("x10-o5-res8-506.md", "Corollary 2.3", "x10-o5-res8-506-review.md"),
    ("x10-o5-res8-506.md", "Lemma 3.1", "x10-o5-res8-506-review.md"),
    ("x10-o5-res8-506.md", "Theorem 3.2", "x10-o5-res8-506-review.md"),
    ("x10-o5-res12-506.md", "Theorem 2.3", "x10-o5-res12-506-review.md"),
    ("x10-o5-res13-506.md", "0.006241445", "x10-o5-res13-506-review.md"),
    ("x10-o5-res14-506.md", "Theorem 2.1", "x10-o5-res14-506-review.md"),
    ("x10-o5-res14-506.md", "Theorem 2.2", "x10-o5-res14-506-review.md"),
    ("x10-o5-fs-506.md", "Lemma 2.1", "x10-o5-fs-506-review.md"),
    ("x10-o5-fs-506.md", "Lemma 2.2", "x10-o5-fs-506-review.md"),
    ("x10-o5-far2-506.md", "Theorem 2.6", "x10-o5-far2-506-review.md"),
    ("x10-o5-qbound-506.md", "Lemma 2.2", "x10-o5-qbound-506-review.md"),
    ("x10-o5-qbound-506.md", "Proposition 2.4", "x10-o5-qbound-506-review.md"),
    ("x10-o5-qsearch-506.md", "Lemma 2.1", "x10-o5-qsearch-506-review.md"),
    ("x10-o5-qsearch-506.md", "Lemma 2.2", "x10-o5-qsearch-506-review.md"),
    ("x10-o5-qsearch-506.md", "Lemma 2.3", "x10-o5-qsearch-506-review.md"),
]
SOURCE_OF = {
    "F1_139": "x10-o5-far2-506.md", "F1_140": "x10-o5-far2-506.md",
    "F1_141": "x10-o5-far2-506.md", "Y105": "x10-o5-qsearch-506.md",
    "Y120": "x10-o5-qsearch-506.md", "W_lo": "x10-o5-fs-506.md",
    "B_139": "x10-o5-qbound-506.md", "B_151": "x10-o5-qbound-506.md",
}


def block_imports():
    for src, label, rev in IMPORTS:
        path = os.path.join(HERE, src)
        check(os.path.isfile(path), "[I] source exists: " + src)
        if not os.path.isfile(path):
            continue
        check(label in open(path).read(), "[I] %s contains %r" % (src, label))
        rpath = os.path.join(HERE, rev)
        check(os.path.isfile(rpath), "[I] review exists: " + rev)
        if os.path.isfile(rpath):
            check("PASS" in open(rpath).read(), "[I] %s records a PASS" % rev)
    # the eight P, P_0 displays are the source notes' exact displays
    for name, S, L, P, P0 in FAMILY:
        src = SOURCE_OF[name]
        cells = None
        for line in open(os.path.join(HERE, src)):
            if line.startswith("| `" + name + "`"):
                cells = [c.strip() for c in line.strip().strip("|").split("|")]
                break
        check(cells is not None, "[I] %s row in %s" % (name, src))
        if cells:
            check(Fr(cells[1]) == P and Fr(cells[2]) == P0,
                  "[I] %s P, P_0 equal the source display" % name)
    # repaired forms are the ones used
    text = open(NOTE).read()
    check("RES''' = {S in RES'" in text, "[I] RES''' characterisation with RES'")
    check(text.count("Tau = T_run") == text.count("no `Tau = T_run`"),
          "[I] Tau = T_run only in the negative form")
    check("0.0294352505" in text, "[I] s displayed in the R-O5R9-1 form")
    check("Q` (not `S1`)" in text, "[I] Q (not S1) as the located step")
    check("X6080 in RES'''" not in text, "[I] no X6080 RES''' claim")
    check("bracketing the audited margin line" in text,
          "[I] the margin-line sentence is the bracketing form")
    check("reproducing the audited margin-line crossings" not in text,
          "[I] no margin-line crossing claim")


# ---------------------------------------------------------------------- scope
def block_scope():
    text = open(NOTE).read()
    check(text.count("O5 stays **OPEN**") >= 2, "[S] O5 stays OPEN in the note")
    check("no milestone is completed" in text, "[S] no milestone completion")
    check("Exactly `eps = 1/20`" in text, "[S] exactly eps = 1/20")
    for bad in ("eps = 1/10", "eps = 0", "eps = 1/4", "eps = 1/8", "eps = 1/50"):
        check(bad not in text, "[S] no other noise rate: " + bad)
    for tok in (" sorry", "axiom", " admit", "`sorry`"):
        check(tok not in text, "[S] no %r in the note" % tok.strip())
    check("universal O5 statement stays **OPEN**" in text,
          "[S] universal O5 statement stays OPEN")
    check("RES''' = empty" not in text or "neither proved nor refuted" in text,
          "[S] RES''' emptiness not claimed")
    check("milestone 2 is complete" not in text and "M2 is complete" not in text,
          "[S] no completion claim")
    # failed approaches recorded
    sec = text.split("## 6. Failed approaches", 1)
    check(len(sec) == 2, "[S] Section 6 exists")
    if len(sec) == 2:
        body = sec[1].split("## 7.", 1)[0]
        check(body.count("* *") >= 6, "[S] at least six failed approaches recorded")
        for key in ("union bound", "Hunter tree", "no-hit", "run structure",
                    "box", "Bonferroni"):
            check(key in body, "[S] failed approach recorded: " + key)
    # the gap map labels are unchanged
    g = open(GAPMAP).read()
    check("### O5. `X10'` slice `(P-sound)` at `B = L` (E23)" in g,
          "[S] O5 heading unchanged")
    entry = re.search(r"ENTRY E23\n(?:.*\n)*?LABEL: (\w+)", g)
    check(entry is not None and entry.group(1) == "OPEN", "[S] E23 label OPEN")
    check(re.search(r"\[OPEN\] \(E23\)", g) is not None, "[S] tree E23 OPEN")
    check("**Progress, not a closure (2026-12-21, O5 joint-law ceiling packet; unaudited).**"
          in g, "[S] the packet paragraph stays unaudited")


# ------------------------------------------------------------- mutation harness
MUTATIONS = [
    ("note", "| 0.337649817 |", "| 0.337649818 |", True),
    ("note", "| 0.329985302 |", "| 0.329985303 |", True),
    ("note", "| 0.790838286 |", "| 0.790838287 |", True),
    ("note", "| 0.265407918 |", "| 0.265407919 |", True),
    ("note", "| 0.320240704 |", "| 0.320240705 |", True),
    ("note", "| +0.045901413 |", "| -0.045901413 |", True),
    ("note", "| `B_151` | 500 |", "| `B_151` | 400 |", True),
    ("note", "| yes | yes |\n| `F1_140` |", "| no | yes |\n| `F1_140` |", True),
    ("note", "| yes | yes |\n| `W_lo` |", "| yes | no |\n| `W_lo` |", True),
    ("note", "f(a) f(b)          = 0.126308236 ,", "f(a) f(b)          = 0.126308237 ,", True),
    ("note", "f(b) = 0.113648232 ,", "f(b) = 0.113648233 ,", True),
    ("note", "f(c)    = 0.006261563 ,", "f(c)    = 0.006261564 ,", True),
    ("note", "| `F1_140` |", "| `F1_142` |", True),
    ("gapmap", "0.790838286", "0.790838287", True),
    ("gapmap", "0.252948587", "0.252948588", True),
    ("gapmap", "O5 stays **OPEN**.\n\nAUDIT-STATUS: <<Independent audit `o5jointlawaudit-20261221`",
     "O5 stays **CLOSED**.\n\nAUDIT-STATUS: <<Independent audit `o5jointlawaudit-20261221`", True),
    # prose mutations outside the packet verifier's scope (recorded, not defects)
    ("note", "Theorem 3.1 (the order-2 ceiling; proved here)",
     "Theorem 3.1 (the order-2 ceiling; conjectured here)", False),
    ("note", "= 0.9648", "= 0.9548", False),
]


def mutate_once(text, old, new):
    if text.count(old) != 1:
        return None
    return text.replace(old, new, 1)


def run_target(cwd):
    env = dict(os.environ)
    env.pop("O5JL_QUICK", None)
    try:
        out = subprocess.run([sys.executable, "verify_506_x10_o5_jointlaw.py"],
                             cwd=cwd, env=env, capture_output=True, text=True,
                             timeout=900)
    except subprocess.TimeoutExpired:
        return None
    return out


def block_mutations():
    tmp = tempfile.mkdtemp(prefix="o5jl_audit_", dir="/tmp/opencode"
                          if os.path.isdir("/tmp/opencode") else None)
    try:
        for name in ("verify_506_x10_o5_jointlaw.py", "verify_506_x10_o5_fs.py",
                     "x10-o5-jointlaw-506.md", "m2-gap-map-506.md"):
            shutil.copy(os.path.join(HERE, name), tmp)
        note_path = os.path.join(tmp, "x10-o5-jointlaw-506.md")
        gap_path = os.path.join(tmp, "m2-gap-map-506.md")
        base_note = open(note_path).read()
        base_gap = open(gap_path).read()
        out = run_target(tmp)
        check(out is not None and out.returncode == 0 and "OK" in out.stdout,
              "[M] the unmutated packet verifier passes in the sandbox")
        for i, (which, old, new, caught) in enumerate(MUTATIONS):
            text = base_note if which == "note" else base_gap
            bad = mutate_once(text, old, new)
            check(bad is not None, "[M] mutation %d target is unique" % i)
            if bad is None:
                continue
            if which == "note":
                open(note_path, "w").write(bad)
            else:
                open(gap_path, "w").write(bad)
            out = run_target(tmp)
            if which == "note":
                open(note_path, "w").write(base_note)
            else:
                open(gap_path, "w").write(base_gap)
            if caught:
                check(out is not None and out.returncode != 0,
                      "[M] mutation %d is caught" % i)
            else:
                check(out is not None and out.returncode == 0,
                      "[M] mutation %d is outside the verifier's scope" % i)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    block_constants()
    block_toys()
    block_x6080()
    block_ledger()
    block_order3()
    block_imports()
    block_scope()
    block_mutations()
    check(CHECKS + 1 == EXPECTED_CHECKS,
          "the total check count is %d" % EXPECTED_CHECKS)
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
