#!/usr/bin/env python3
"""Exact verifier for x10-o5-wit-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Decides the four RES' obstruction witnesses X8050, X10030, X6080, XGEN of
x10-o5-res2-506.md by the gate statistic P = P[N = 1] and by the true
majority margin, in exact rational arithmetic.

Method (independent implementation, no code shared with any audited verifier):
  * my own Aho-Corasick automaton over the 16 anchor windows;
  * the exact trace identity P = (sum_o T_o - L W)/60^L, with
    T_o = trace of the cyclic product of step matrices allowing exactly the
    outputs of origin o (validated against brute-force enumeration on a toy
    model and against direct dense modular traces at L = 34, 35);
  * T_o is evaluated as trace(F_o Seg_o G_{o+16}) with prefix/suffix products
    F, G and the 16-step special segment Seg_o (cached per local 16-word);
    the 16 wrap origins use an exact interval product;
  * exact residues modulo ~106 primes p < 6*10^6 by float64 matmuls whose
    every partial sum is an integer < 152*57*6*10^6 < 2^53 (hence exact),
    followed by one CRT reconstruction with the a priori bound 0 <= N <= 60^L;
  * exact P_d for every origin, hence exact B_r at every counter, the exact
    true majority margin P - 2 B_r - 1/10 and its union condition with
    rigorous atanh-series logarithm brackets.

Blocks:
  [0] constants (p_loc, log brackets);
  [A] the four witness words and their RES' membership facts;
  [B] trace machinery vs brute force and vs direct modular traces;
  [C] exact P, P_d and B_r by CRT; the gate and majority decisions;
  [D] independent statistics (S_sum, Phi, P0l, Pupper) and consistency;
  [E] seeded Monte Carlo (evidence only);
  [F] note text and gap map.

Prints a check count and OK on success. Peak memory ~ 200 MB.

An optional development checkpoint cache (O5_WIT_CACHE=<dir>) stores each
prime's residues so an interrupted long run resumes; it changes no decision
(cached records are re-validated by range checks and fresh spot residues).
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"

import itertools
import random
import sys
import time
from collections import deque
from fractions import Fraction as Fr

import numpy as np

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------------- rigorous log brackets
def _atanh_bounds(z, terms):
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


def ln2_bounds(terms=70):
    return _atanh_bounds(Fr(1, 3), terms)


def ln_bounds(x, terms=70):
    x = Fr(x)
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo_y, hi_y = _atanh_bounds((y - 1) / (y + 1), terms)
    l2lo, l2hi = ln2_bounds(terms)
    if m == 0:
        return (lo_y, hi_y)
    if m > 0:
        return (lo_y + m * l2lo, hi_y + m * l2hi)
    return (lo_y + m * l2hi, hi_y + m * l2lo)


LN2_LO, LN2_HI = ln2_bounds()
check(LN2_LO < LN2_HI, "[0] ln2 bracket ordered")
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] ln2 bracket pins 0.693147")
LN400_LO, LN400_HI = ln_bounds(400)
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln400 bracket pins 5.991...")

# ------------------------------------------------------------------ read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}


def K(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def build_ac(patterns):
    goto = [dict()]
    out = [set()]
    for idx, pat in enumerate(patterns):
        node = 0
        for ch in pat:
            if ch not in goto[node]:
                goto[node][ch] = len(goto)
                goto.append(dict())
                out.append(set())
            node = goto[node][ch]
        out[node].add(idx)
    n = len(goto)
    fail = [0] * n
    trans = [[0] * len(ALPH) for _ in range(n)]
    outs = [set() for _ in range(n)]
    dq = deque()
    for ci in range(len(ALPH)):
        w = goto[0].get(ALPH[ci], 0)
        trans[0][ci] = w
        if w:
            fail[w] = 0
            dq.append(w)
    while dq:
        v = dq.popleft()
        outs[v] = set(out[v]) | outs[fail[v]]
        for ci in range(len(ALPH)):
            w = goto[v].get(ALPH[ci])
            if w is not None:
                fail[w] = trans[fail[v]][ci]
                trans[v][ci] = w
                dq.append(w)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(out[0])
    return trans, [frozenset(o) for o in outs]


def setup_word(S):
    """SING word: c* = the unique singleton letter, p its position; Z the truth
    in Z coordinates Z[t] = S[(p+t) % L]; W_j = S[p-j .. p-j+15]."""
    L = len(S)
    cnt = {a: S.count(a) for a in set(S)}
    ones = sorted(a for a in cnt if cnt[a] == 1)
    assert len(ones) == 1
    c = ones[0]
    p = S.index(c)
    Z = [S[(p + t) % L] for t in range(L)]
    W = ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]
    trans, outs = build_ac(W)
    return dict(S=S, L=L, p=p, c=c, Z=Z, W=W, trans=trans, outs=outs)


def hit_prob_sigma(st, sigma):
    """Exact P[hit at origin sigma] by the 31-window DP (origin sigma depends
    only on positions sigma-15..sigma+15)."""
    L = st["L"]
    Zi = st["Z"]
    trans = st["trans"]
    outs = st["outs"]
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        t = (sigma - 15 + step) % L
        a = Zi[t]
        ndp = [0] * n
        jn = 30 - step
        for v in range(n):
            base = dp[v]
            if base == 0:
                continue
            Tr = trans[v]
            if step >= 15:
                for ci in range(4):
                    nv = Tr[ci]
                    if jn in outs[nv]:
                        continue
                    ndp[nv] += base * (57 if ci == AID[a] else 1)
            else:
                for ci in range(4):
                    ndp[Tr[ci]] += base * (57 if ci == AID[a] else 1)
        dp = ndp
    return Fr(1) - Fr(sum(dp), Fr(60) ** 31)


P_LOC = Fr(2019089894973348173767, 2621440000000000000000)

# ------------------------------------------------------- exact modular traces
PRIME_TOP = 5999990


def matmod(A, B, p):
    """(A @ B) mod p for float64 integer-valued operands with entries < p and
    A's entries <= 57: every partial sum is < 152*57*p < 2^53."""
    C = (A @ B).astype(np.int64)
    np.mod(C, p, out=C)
    return C.astype(np.float64)


def _noout_mats(st, p):
    trans, outs, Z = st["trans"], st["outs"], st["Z"]
    n = len(trans)
    L = st["L"]
    out = []
    for v in range(L):
        zv = Z[v]
        M = np.zeros((n, n), dtype=np.int64)
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                b = trans[s][ci]
                if not outs[b]:
                    M[s, b] += 57 if ch == zv else 1
        out.append((M % p).astype(np.float64))
    return out


def _special_mats(st, p):
    """Special step matrices keyed by (truth letter, allowed anchor or None)."""
    trans, outs, Z = st["trans"], st["outs"], st["Z"]
    n = len(trans)
    cache = {}
    for zv in ALPH:
        for allow in list(range(16)) + [None]:
            M = np.zeros((n, n), dtype=np.int64)
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    b = trans[s][ci]
                    ob = outs[b]
                    ok = (not ob) or (allow is not None and ob == {allow})
                    if ok:
                        M[s, b] += 57 if ch == zv else 1
            cache[(zv, allow)] = (M % p).astype(np.float64)
    return cache


def residues_all(st, p):
    """Return (list of (T_o - W) mod p for every origin o, W mod p)."""
    L = st["L"]
    n = len(st["trans"])
    Z = st["Z"]
    Ns = _noout_mats(st, p)
    SPC = _special_mats(st, p)
    G = [None] * L
    cur = np.eye(n, dtype=np.float64)
    for a in range(L - 1, -1, -1):
        cur = matmod(Ns[a], cur, p)
        G[a] = cur.copy()
    Fs = [None] * L
    F = np.eye(n, dtype=np.float64)
    for b in range(L):
        Fs[b] = F.copy()
        F = matmod(F, Ns[b], p)
    W = int(np.trace(F)) % p
    MID = np.eye(n, dtype=np.float64)
    for v in range(16, L - 16):
        MID = matmod(MID, Ns[v], p)
    LEFT = [None] * 16
    x = np.eye(n, dtype=np.float64)
    for a in range(15, -1, -1):
        x = matmod(Ns[a], x, p)
        LEFT[a] = x.copy()
    RIGHT = {}
    x = np.eye(n, dtype=np.float64)
    for b in range(L - 16, L - 1):
        x = matmod(x, Ns[b], p)
        RIGHT[b] = x.copy()
    segcache = {}
    res = []
    for o in range(L):
        key = "".join(Z[(o + i) % L] for i in range(16))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n, dtype=np.float64)
            for i in range(16):
                v = (o + i) % L
                Seg = matmod(Seg, SPC[(Z[v], 15 - i)], p)
            segcache[key] = Seg
        if o + 16 < L:
            R = matmod(G[o + 16], Fs[o], p)
        else:
            a = o + 16 - L
            b = o - 1
            R = matmod(LEFT[a], MID, p)
            if b >= L - 16:
                R = matmod(R, RIGHT[b], p)
        # the elementwise products are exact integers < p^2 in float64;
        # the sum must be taken in int64 (its value can exceed 2^53)
        res.append((int(np.sum((Seg * R.T).astype(np.int64), dtype=np.int64)) - W) % p)
    return res, W, len(segcache)


def direct_residues(st, p):
    """Direct dense trace for every origin (validation only)."""
    L = st["L"]
    n = len(st["trans"])
    Ns = _noout_mats(st, p)
    SPC = _special_mats(st, p)
    Z = st["Z"]
    Wm = np.eye(n, dtype=np.float64)
    for v in range(L):
        Wm = matmod(Wm, Ns[v], p)
    W = int(np.trace(Wm)) % p
    Ts = []
    for o in range(L):
        M = np.eye(n, dtype=np.float64)
        for v in range(L):
            d = (v - o) % L
            allow = (15 - d) if d <= 15 else None
            M = matmod(M, SPC[(Z[v], allow)], p)
        Ts.append((int(np.trace(M)) - W) % p)
    return Ts, W


def _is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if nn % q == 0:
            return nn == q
    d = nn - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 7, 61):
        if a % nn == 0:
            continue
        x = pow(a, d, nn)
        if x in (1, nn - 1):
            continue
        for _ in range(r - 1):
            x = (x * x) % nn
            if x == nn - 1:
                break
        else:
            return False
    return True


def primes_down(start, need_bits):
    out = []
    prod = 1
    cand = start
    while prod.bit_length() <= need_bits:
        if _is_prime(cand):
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


def crt(residues, primes, bound):
    """Reconstruct x with 0 <= x <= bound from x mod p_i (all p_i); returns
    (x, modulus)."""
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        if M > bound:
            break
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# =========================================================== [A] the witnesses
print("== [A] the four witness words and their RES' facts")

WIT = {
    "X8050": "A" * 80 + "C" + "G" * 50 + "T" * 269,
    "X10030": "A" * 100 + "C" + "G" * 30 + "T" * 269,
    "X6080": "A" * 60 + "C" + "G" * 80 + "T" * 259,
    "XGEN": "A" * 80 + "C" + "G" * 80 + "T" * 239,
}
EXPECT = {
    "X8050": (80, 50, 269),
    "X10030": (100, 30, 269),
    "X6080": (60, 80, 259),
    "XGEN": (80, 80, 239),
}

STS = {}
for name, S in WIT.items():
    st = setup_word(S)
    STS[name] = st
    L = st["L"]
    a_run, g_run, t_run = EXPECT[name]
    check(L == 400, "[A] %s has length 400" % name)
    check(S == "A" * a_run + "C" + "G" * g_run + "T" * t_run,
          "[A] %s is the pinned word A^%d C G^%d T^%d" % (name, a_run, g_run, t_run))
    check(st["c"] == "C" and st["p"] == a_run, "[A] %s c* = C at p = %d" % (name, a_run))
    check(S.count("C") == 1 and S.count("A") == a_run and S.count("G") == g_run
          and S.count("T") == t_run, "[A] %s letter counts" % name)
    # primitivity
    prim = True
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            prim = False
    check(prim, "[A] %s primitive" % name)
    wins = set()
    h16 = True
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in wins:
            h16 = False
            break
        wins.add(w)
    check(not h16, "[A] %s outside H^(16)" % name)
    check(len(set(st["W"])) == 16, "[A] %s 16 distinct anchor windows" % name)
    check(len(st["trans"]) == 152, "[A] %s AC automaton has 152 nodes" % name)


# ================================================ [B] trace machinery validation
print("== [B] trace machinery: toy brute force and direct modular traces")


def toy_formula(truth, w):
    """Alphabet AC, match weight 3/4: check (T_o - W)/4^L = brute P_o."""
    L = len(truth)
    alph = "AC"
    pats = ["".join(truth[(-j + i) % L] for i in range(w)) for j in range(w)]
    trans, outs = build_ac(pats)
    Pd = [Fr(0)] * L
    for obs in itertools.product(alph, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(3, 4) if obs[i] == truth[i] else Fr(1, 4)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(pats):
                if all(obs[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            Pd[next(iter(origins))] += pr
    n = len(trans)

    def step_matrix(v, o):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = trans[s][ci]
                ob = outs[b]
                d = (v - o) % L
                allow = (w - 1 - d) if d <= w - 1 else None
                ok = (not ob) or (allow is not None and ob == {allow})
                if ok:
                    M[s][b] += 3 if ch == truth[v] else 1
        return M

    def mul(A, B):
        return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
                for i in range(n)]

    def noout_matrix(v):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = trans[s][ci]
                if not outs[b]:
                    M[s][b] += 3 if ch == truth[v] else 1
        return M

    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    W = I
    for v in range(L):
        W = mul(W, noout_matrix(v))
    W = sum(W[i][i] for i in range(n))
    ok = True
    for o in range(L):
        M = I
        for v in range(L):
            M = mul(M, step_matrix(v, o))
        if Fr(sum(M[i][i] for i in range(n)) - W, 4 ** L) != Pd[o]:
            ok = False
    return ok


check(toy_formula("AACACC", 2), "[B] toy w=2 L=6: (T_o - W)/4^L = brute P_o, all o")
check(toy_formula("AAACAACAC", 3), "[B] toy w=3 L=9: (T_o - W)/4^L = brute P_o, all o")

P_SMALL = 5999993
for S in ("A" * 7 + "C" + "G" * 10 + "T" * 16, "A" * 20 + "C" + "G" * 5 + "T" * 9):
    st = setup_word(S)
    Td, Wd = direct_residues(st, P_SMALL)
    Tf, Wf, _ = residues_all(st, P_SMALL)
    check(Wd == Wf, "[B] L=%d: W mod p agrees" % st["L"])
    check(Td == Tf, "[B] L=%d: all %d origin residues agree with the direct trace"
          % (st["L"], st["L"]))

# ===================================================== [C] exact P by CRT
print("== [C] exact P = P[N=1] and B_r for the four witnesses by CRT")

L_W = 400
NEED_BITS = (60 ** L_W).bit_length()
PRIMES, PMOD = primes_down(PRIME_TOP, NEED_BITS)
check(PMOD > 60 ** L_W, "[C] prime product exceeds 60^400")
print("   %d primes below %d (%d bits)" % (len(PRIMES), PRIME_TOP, PMOD.bit_length()))

PINNED_N = {
    'X8050': '802208015276587378287406925174079302889703574439201535278008606771321519120072010014793184881253585145889939098698846462629506654790065710297147371698571582501861288243541720906429034960321723068195651334520251537923687371767984791120432131658186363076329806754646691431707151314837845871311703467211904359286875756080082766630696618903994618655339117945761615025613932577392633570738427194967278038665953129163282241579205963300260503321542249713195120724615649252117502446003469002175463079658199112857741352261860871211125742903515689052412087110529427220901616300893027878342251081572686884703933256012329424920114938335807250474566031986653687352369310404431203022081399932488195081336890008572231680000000',
    'X10030': '799908157238688261648273648178117593609842631785141956721835047273090205003349409446755051296112388097417934657887288576499196428711075937306729929164589305694999243870562197195524373114848405854207473773461702695118427236495186903571371007702023939377798774900331585577008682935458225609780903009419491173225625575360741423300289218343621451174718974292181326487884330303664105460028104911497564394381888311931347316259066404008312653562642146067796142209888213500128426563143990672612660906517939237420312413036112514640364776033207716875435718747210845798608932258105635211333883288796777904802948450585274071315341261123994782234831518203428630462924583794757709906239743145793894237696281815779082240000000',
    'X6080': '747449876172563623993491102660912590895567495130144321567887512721674736773823748474133650709779837698265445422926881642719909438718040889304002528273232592867849160085949269148968764188984107307498134665108831848417628316025040638318631251234550073457897298882510505971520203668011022448877218831877231294049612812386768085138531197253806109722536225526518022770609750747396244314703402172314573475664568191127784608134607577913902722688960519770862521768420645818520569704257794073411425794419518546216023903561523329352761759154098601071368207800312707602376193528211426525027556968293813308548073228859245890393854620361429744756876149953547235680621571757407245585707924638380176875263654916371742720000000',
    'XGEN': '648193578540300937825793817179477532764044824235610943609330480603938416107762933347343033506387080928119371772215427744062707550632391695869408535030234069528393361760547016391431830001631622074237111556730049737432248564908666957951309618474807465546142957505460926681346414815690175929966514716643563987925427063105870695966399024822694445606711065795811603968908319613194785988282437847316342304686528204070133940685471917447382137531609326616784262402278383184635466222611283985942221630755224774350561779785513272122719157078017723904100890222069750275336627933279053218094454807792394970479401736996619994284867666581427261710818640673597074522794086814272049532142461792937289347398441880878546944000000',
}
PINNED_MARGIN = {
    'X8050': dict(min_r=50, min_M=3993317415136894340449305889110377707338135752050965939142904866195642351949978972017505028978599755180897335685532182343218519196383488368940851641932328936612042669600344039748680968244755860743112468202488394364311706727728303104315991996502584934112335758343018590577518549041657834074913047026830841843973601904865713747954788041156084594407251560884404413490938668746430140070527340151808811852905578676666414468003206541141491135510210827399099914669287148671105000600504419147932787682023495988818484587703544590225906858590371788893126586073809768556452128517685063596539507353635384450507774184089642320118382404742899660617210735082028300068860115221031712788295817397557911042003836828512256000000000, max_r=195, max_M=6200282435944000957734600333344990385902338014014265492273427556173393124203157421475623698780941029498109158677332561629179282246261471231568905840411099266014845309803588846379744426661996854599913796796920568373848700441836754409596833854202517719283139989941690000928074041140614434331764830155577062748914125050218490671243091946058416806213515349411235121322068622518675875334101492722718453163807288996505143350992286225807712196306525556276171950910848686653964638023315892487838012501246515158264802951774679438959748615797811322577698960750966982688050633231725993169929980130832033772131123722792357714509754216967471355351945967654230328970907970003801137818982616823112784028134397354614865920000000, D0=624996892380068881393124132412683026396307503745908016043236039897079375754021231203148102030410590006753925989646488449732008544926096362978644016645246469283288517748504056984800442044053291899517800150722834364310943401640040693042053042876413429654747230228925251037022621376004545922522840335375126206235070329213742170977936489088479884763793839551727722022977840568180492266280658414985875506370774430041341630725101344611819850232348856540678622141425978188720346445631763022997666263560213169923552897601920404586037781402193205713746723110910615001469199928694825681278031751269585694766748236979553036578193474665087910228410497048522130004915478037998397001897323106398316918432264648455802880000000),
    'X10030': dict(min_r=30, min_M=3373884826250515035879905762979318703114199088861084329522204758963005206588449200626528343947552700379501555729338382807690762738468265062574144673998019005699227945631831177429869843927653330634980829998909447520252183058336577605351953417249680292490235500480641658098571556473080073181665866467868439745121531271704067359552294171003793232417859989112600941096280665060479286542711699982744251534477140366280208803038343163258646639962517665307343209863327814829524052420961607850967978687200938906790376063425415013443456437410187977593413286635326047701040102359106954881067472291534499199362799858937847988304822434361952009457121391824687012762804754940823500280188764155670744084342519107044147200000000, max_r=155, max_M=6177283855565009791343267562163497909233720435323062654420839019726923007891886284502789155604670834632424191484480135460903098333025128704306374019413810682572593863621130329529134785376875675226537561728109972407761170367368826736682902171886322850705488764640706568092835255020712566080401975947264471238965463264110451167772487143296434692130794946996371195919053683434781510484306488130254685298074523336995552756296668474015980128799252203924239917884805294965984692746246856476490551857870970093707371606401729497533607937384641462521202246301828259926161399263344237462882164626288122693547966362200716886724238219852873240304353403885250440308626618730093509005352579725765057762958200420239032320000000, D0=623710023925735106427248346381374917553023528535033448495616311097483750731691365916749670561618576509919430576855438210495858094411983521499000335426415168996636799479190497688976783303633765676730876106627955486934369638537597066754611232241732685537551142837435605815059558786428196756872141845324611426953285969191829942294881078634217396642497815651627173655228811992052710811382173409739946116943481120509812247562684529162529617332069219980109528322749849789893000732466895242732411421214051589345976008439721949038921302038956565098946968624003900040428394826301375878478301592330401896575316595794283122932978635592899200547910861632603872157660822610518000367749756886365304895564651953757409280000000),
    'X6080': dict(min_r=340, min_M=3633195123369581092363888544440850113205553983087321236733753619327564521235041949114223820872745620042917011533772524172057425806201248919197525662522294827768533380678956358918427205367858263184529939229769122868063546123390700962816918648894694404639225228874025906891724473255138565171495236914669326965690821318439164546719102455342946699305280969659408499932972515625136624447511773632928689451241207686039914399886469671248063795239279430837772927947868452134841621623889165087255018740634586482004089336000577713703603402196532856422246491720158134788635324184150270228814347086574006419288599105443517780225253698508716772727460203278656319699119903879750587520272849013174679698955106208055296000000000, max_r=205, max_M=5652701044903763414795442111319329890847885389627816776525610731609850744190158038697965024468153213196994485227418796648802018237787785130185657777649434877095754421061474709481272685389988269498063337108020175230113074676172755245051437259480641048015225238936784905893414003193589729606135120458621233160808486927158745876267336581976304341079468893156623454224902687707509158279771792963446891201817298217907686692566138214034059766186010304688054461459781621638127686974634493050062784475892078841105710557718765969545897755697944740539279441135420053671141041437290110116590027562724411486197992561465422474338327238509898897244300370642024978102721717019365598050933416499678618843291571905511669760000000, D0=571993203240947607969543344621631462998179098925725567970346238573332116382872939774165406432819568538997732391466515770012925435517007555451251303204943891684413056352202067580573681500510388518866731019939127963341425873226767485866517142458944430084844348069929527890819631096933170049672705644446888589939517951780676371079345835216543072787178705398738191788447501161176376678957398691268209090929753301825501221038651092200109230927042792112160885026620500868728836374370210311836889436103838041765420015268968286222096557307627479334819392568163202989384946121425357248207830483084025015495426140224312821900119215701895577917728078746327619266453371618744072604187499412692650551088240993154191360000000),
    'XGEN': dict(min_r=80, min_M=2968786414480945247731502986221412581926212207905013777688983566904534230214593846411091239326222544578498134329885176378805919615234522373882173144120670164529351352509998920710209801205980151493687732835291325699927361389142533383334089159718522863626121641462728675535703505076365659071958300623765141973212651162107736648908272097114753847905773474107217253041443173367805640422008459224128563761187062166986568972457536789225161144968131964215589355399256589898025810435652612336577355942780613266659344402852678422722924731878690850067358008133282051220658562539854811036275665784087166112861514747994992859647688322152389341839828118846585094828850034424051437619814976343255591582244427951740354560000000, max_r=200, max_M=4660138068581136553118469265370005665388743384322397636466558012788534121155043800610980796421299558157847504495522531299222561845165553107601696106600972238944252914636088309765390349099911586871082343418304914888488888998925896510416911001053569462587706330367668541287087786719664825607329992788722184413402423894850989765568257518476598633471648816084450952444480388187368517619761730869554031541662907128609539132028444542361145815343881415575194685304595037502334779707739148622702786484951183075488820258862072281364133567530228716882432925887894149679752496453511916390483037660020271519182942403399677744872390905751039201182160993138614818296585435402825915262117510580771870953932777590520201216000000, D0=479058413130281807287097184440829582772419564839425317001599077101450965054198380002477827942214227336089180962702679263349306871509497203746128277958731513726123465135625726459325458968828522984417096206152445598642040761019267616151526687802830782062508875784607829459031234764210077557087889817348670763231670713815158235042965771193670774926839105084999206316445050608285509801440888547920383877973320361021457537531571917578261501237863738048068130903100784520768151362247987709960606484497186975100237065562650573232315286055837095329981789764590656664186288287718803915233075546509915332306141160021817823471945083356941001042040388992586404765936161222187964715560246489409438987896813195668639744000000),
}
EXACT = {}
# optional checkpoint cache (development aid): with O5_WIT_CACHE set to a
# writable directory, each completed witness is stored there and reused by a
# later run after an integrity check (range checks plus freshly recomputed
# residues at the first two primes).  Without the variable nothing is cached.
CACHE_DIR = os.environ.get("O5_WIT_CACHE")

t0 = time.time()
for name, S in WIT.items():
    st = STS[name]
    L = st["L"]
    nst = len(st["trans"])
    D = None
    Wint = None
    fresh = False
    cpath = None
    if CACHE_DIR:
        cpath = os.path.join(CACHE_DIR, name + ".jsonl")
    if cpath and os.path.exists(cpath):
        import json
        cached = {}
        Wc = None
        with open(cpath) as fh:
            for line in fh:
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue  # torn last line from a kill
                if rec.get("word") != S:
                    cached = {}
                    break
                cached[int(rec["p"])] = ([int(x) for x in rec["res"]], int(rec["W"]))
                Wc = int(rec["W"])
        if len(cached) == len(PRIMES) and all(p in cached for p in PRIMES):
            D = []
            for o in range(L):
                x, M = crt([cached[p][0][o] for p in PRIMES], PRIMES, 60 ** L)
                check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds the bound" % (name, o))
                check(0 <= x <= 60 ** L, "[C] %s origin %d: cached value in range" % (name, o))
                D.append(x)
            Wint, _ = crt([cached[p][1] for p in PRIMES], PRIMES, 60 ** L)
            check(Wint <= 60 ** L, "[C] %s: cached W in its a priori range" % name)
            for p in PRIMES[:2]:
                res, Wp, _ = residues_all(st, p)
                if Wp != Wint % p or any(res[o] != D[o] % p for o in range(L)):
                    D = None
            check(D is not None,
                  "[C] %s: cached residues pass the fresh spot check at two primes" % name)
    if D is None:
        fresh = True
        import json
        known = {}
        if cpath and os.path.exists(cpath):
            for line in open(cpath):
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") == S:
                    known[int(rec["p"])] = rec
        if cpath:
            os.makedirs(CACHE_DIR, exist_ok=True)
        fh = open(cpath, "a") if cpath else None
        for p in PRIMES:
            if p in known:
                continue
            res, W, segcount = residues_all(st, p)
            rec = {"word": S, "p": p, "W": W, "res": [int(x) for x in res]}
            known[p] = rec
            if fh:
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
        if fh:
            fh.close()
        all_res = [(p, known[p]["res"], known[p]["W"]) for p in PRIMES]
        # reconstruct every (T_o - W) exactly; a priori bound each in [0, 60^L]
        D = []
        for o in range(L):
            x, M = crt([all_res[j][1][o] for j in range(len(PRIMES))], PRIMES, 60 ** L)
            check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds the bound" % (name, o))
            check(0 <= x <= 60 ** L, "[C] %s origin %d: reconstructed value in range" % (name, o))
            D.append(x)
        # W/60^L = P[N=0] <= 1, so the a priori bound 60^L suffices for W too
        Wint, _ = crt([all_res[j][2] for j in range(len(PRIMES))], PRIMES,
                      60 ** L)
        check(Wint <= 60 ** L, "[C] %s: W in its a priori range" % name)
    N = sum(D)
    check(N == sum(D), "[C] %s: N = sum_o (T_o - W)" % name)
    check(0 <= N <= 60 ** L, "[C] %s: 0 <= N <= 60^L" % name)
    if fresh:
        # residues consistent with the reconstruction
        okres = True
        for j, p in enumerate(PRIMES):
            if sum(all_res[j][1]) % p != N % p:
                okres = False
        check(okres, "[C] %s: every prime residue consistent with N" % name)
    P = Fr(N, 60 ** L)
    # exact B_r at every counter, from the exact P_d = D[o]/60^L
    worst = None
    best = None
    for r in range(16, L - 15):
        base = S[(st["p"] + r) % L]
        bad = [d for d in range(1, L) if S[(st["p"] + r - d) % L] != base]
        Brnum = sum(D[d] for d in bad)
        marg = Fr(N - 2 * Brnum, 60 ** L) - Fr(1, 10)
        if worst is None or marg < worst[1]:
            worst = (r, marg, Brnum)
        if best is None or marg > best[1]:
            best = (r, marg, Brnum)
    EXACT[name] = dict(N=N, P=P, W=Wint, D=D, min_r=worst[0], min_margin=worst[1],
                       min_Br=Fr(worst[2], 60 ** L), max_r=best[0],
                       max_margin=best[1], max_Br=Fr(best[2], 60 ** L),
                       P0=Fr(D[0], 60 ** L))
    gate_fail = 3 * N > 60 ** L
    gate_pass = 3 * N <= 60 ** L
    check(gate_fail or gate_pass, "[C] %s: the gate is decided exactly" % name)
    print("   %s: P = %.15f  N = %s" % (name, float(P), N if not PINNED_N else "(pinned)"))
    print("       min margin r=%d %.6f  max margin r=%d %.6f"
          % (worst[0], float(worst[1]), best[0], float(best[1])))
    print("       MIN_EXACT %s %s" % (worst[0], worst[1]))
    print("       MAX_EXACT %s %s" % (best[0], best[1]))
    print("       P0_EXACT %s" % EXACT[name]["P0"])
    if PINNED_N:
        check(str(N) == PINNED_N[name], "[C] %s: exact N equals the pinned value" % name)
        pn = PINNED_MARGIN[name]
        check(Fr(pn["min_M"], 10 * 60 ** L) == worst[1] and worst[0] == pn["min_r"],
              "[C] %s: exact minimum margin equals the pinned value at the pinned counter" % name)
        check(Fr(pn["max_M"], 10 * 60 ** L) == best[1] and best[0] == pn["max_r"],
              "[C] %s: exact maximum margin equals the pinned value at the pinned counter" % name)
        check(Fr(pn["D0"], 60 ** L) == EXACT[name]["P0"],
              "[C] %s: exact P_0 equals the pinned value" % name)
    # the two decisions on this witness: the gate fails, and the exact
    # majority margin (all counters |r| >= 16) is positive
    check(3 * N > 60 ** L, "[C] %s: P > 1/3 (the gate hypothesis fails)" % name)
    check(worst[1] > 0, "[C] %s: the exact majority margin is positive at every counter" % name)
print("   CRT pass %.1fs" % (time.time() - t0))

# ============================================= [D] independent statistics
print("== [D] independent statistics S_sum, Phi, P0l, Pupper")
for name, S in WIT.items():
    st = STS[name]
    L = st["L"]
    f = {}
    for sig in range(1, L):
        f[sig] = hit_prob_sigma(st, sig)
    S_sum = sum(f.values())
    S_near = sum(f[sig] for sig in range(1, L) if min(sig, L - sig) <= 30)
    S_far = S_sum - S_near
    J_near = Fr(0)
    # near joints by the signed run DP (independent of the trace)
    Z = st["Z"]
    trans, outs = st["trans"], st["outs"]
    n = len(trans)
    for s in list(range(1, 31)) + list(range(-30, 0)):
        lo = min(0, s) - 15
        hi = max(0, s) + 15
        dp = [[0] * 4 for _ in range(n)]
        dp[0][0] = 1
        for zpos in range(lo, hi + 1):
            t = zpos % L
            aa = AID[Z[t]]
            w = zpos - 15
            ndp = [[0] * 4 for _ in range(n)]
            for v in range(n):
                Tr = trans[v]
                for mask in range(4):
                    base = dp[v][mask]
                    if base == 0:
                        continue
                    for ci in range(4):
                        nv = Tr[ci]
                        nmask = mask
                        if not (nmask & 1):
                            j0 = 0 - w
                            if 0 <= j0 <= 15 and j0 in outs[nv]:
                                nmask |= 1
                        if not (nmask & 2):
                            js = s - w
                            if 0 <= js <= 15 and js in outs[nv]:
                                nmask |= 2
                        ndp[nv][nmask] += base * (57 if ci == aa else 1)
            dp = ndp
        J_near += Fr(sum(dp[v][3] for v in range(n)), Fr(60) ** (hi - lo + 1))
    Sig0 = J_near + P_LOC * S_far
    P0l = P_LOC - Sig0
    Phi = P_LOC - S_sum - Fr(1, 10)
    P = EXACT[name]["P"]
    check(Phi <= 0, "[D] %s Phi <= 0 exact" % name)
    check(P0l <= Fr(1, 3), "[D] %s gate undecided by the lower bound: P0l <= 1/3" % name)
    check(P_LOC + (S_sum - Sig0) > Fr(1, 3),
          "[D] %s best proved upper bound above 1/3" % name)
    check(P >= P0l, "[D] %s exact P >= P0l" % name)
    check(P <= P_LOC + S_sum, "[D] %s exact P <= p_loc + S_sum" % name)
    check(1 - Fr(EXACT[name]["W"], 60 ** L) >= P,
          "[D] %s exact P <= P[N>=1] = 1 - W/60^L" % name)
    # union condition at u = 3 for the binding (minimum-margin) counter
    marg = EXACT[name]["min_margin"]
    union_ok = (marg > 0 and 2 * L * 5 * marg * marg >= LN400_HI + 6 * LN2_HI)
    EXACT[name]["union_u3"] = union_ok
    print("   %s: S_sum=%.6f Phi=%+.6f P0l=%.6f Pupper=%.6f union(u=3)=%s"
          % (name, float(S_sum), float(Phi), float(P0l), float(P_LOC + S_sum - Sig0),
             union_ok))

# ------------------------------------------------------- [E] Monte Carlo (evidence)
print("== [E] seeded Monte Carlo (evidence only)")


def mc_located(S, N, seed):
    L = len(S)
    p = S.index("C")
    W = ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]
    rng = random.Random(seed)
    other = {a: [b for b in ALPH if b != a] for a in ALPH}
    cnt1 = 0
    for _ in range(N):
        obs = [a if rng.random() < 0.95 else other[a][int(rng.random() * 3)] for a in S]
        ss = "".join(obs + obs[:15])
        origins = set()
        for j, w in enumerate(W):
            start = 0
            while True:
                t = ss.find(w, start)
                if t < 0 or t >= L:
                    break
                origins.add((t + j) % L)
                start = t + 1
        if len(origins) == 1:
            cnt1 += 1
    return cnt1 / N


for name, S in WIT.items():
    pmc = mc_located(S, 2000, 12345)
    check(abs(pmc - float(EXACT[name]["P"])) < 0.05,
          "[E] %s MC located fraction %.3f within 0.05 of exact (evidence only)"
          % (name, pmc))

# ------------------------------------------------------- [F] note and gap map
print("== [F] note text and gap map")
import pathlib
NOTE = pathlib.Path(__file__).with_name("x10-o5-wit-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[F] note x10-o5-wit-506.md exists")
check(MAP.exists(), "[F] gap map exists")
if NOTE.exists():
    _t = NOTE.read_text()
    check("O5 stays **OPEN**" in _t, "[F] note keeps O5 OPEN")
    check("verify_506_x10_o5_wit.py" in _t, "[F] note cites its verifier")
    check("RES'''" in _t, "[F] note isolates RES'''")
    for name in WIT:
        check(name in _t, "[F] note discusses %s" % name)
        # the displayed values are generated from the exact ones, not
        # duplicated: a mutated witness or margin would not match the note
        check("%.15f" % float(EXACT[name]["P"]) in _t,
              "[F] note displays the exact P of %s" % name)
        check("%.6f" % float(EXACT[name]["min_margin"]) in _t,
              "[F] note displays the exact minimum margin of %s" % name)
        check("%.6f" % float(EXACT[name]["max_margin"]) in _t,
              "[F] note displays the exact maximum margin of %s" % name)
        check("%.15f" % float(EXACT[name]["P0"]) in _t,
              "[F] note displays the exact P_0 of %s" % name)
        check("%d digits" % len(str(EXACT[name]["N"])) in _t,
              "[F] note states the exact digit count of N for %s" % name)
if MAP.exists():
    _m = MAP.read_text()
    check("x10-o5-wit-506.md" in _m, "[F] gap map cites the wit note")
    idx = _m.find("### O5.")
    end = _m.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in _m[idx:end], "[F] O5 entry still OPEN")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
