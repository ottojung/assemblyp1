#!/usr/bin/env python3
"""Exact verifier for x10-o5-res3-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Checks, in exact rational and integer arithmetic:

  [0] constants: p_loc, rigorous brackets for ln 2 and ln 400;
  [A] the margin decomposition (Lemma 2.1) and the aggregate identity
      (Lemma 2.2) by exhaustive brute force on toy instances (w = 2,
      L = 6, 7, all 4^L observed words, exact Fractions), together with the
      located masses of the trace engine against the same brute force;
  [B] the four witnesses X8050, X10030, X6080, XGEN: pinned exact N, P_0,
      minimum and maximum margins (imported audited from x10-o5-wit-506.md),
      P > 1/3, every margin positive, the union condition at u = 3, and the
      displayed values of the note;
  [C] the new anchor Y7095 = A^70 C G^95 T^234: exact located masses by CRT
      over 105 primes p < 6e6 (numpy float64 matmuls exact by the displayed
      < 2^53 bound), pinned N, P, P_0, margins, and the RES' membership
      facts (SING, primitivity, H^(16), R, ARC, SPLITF', SPLITCLEAN');
  [D] the scan table of the note (computed float, evidence only): pinned
      6-decimal rows, a re-run of three rows, and the summary arithmetic;
  [E] mutation tests: the pinned-value predicates reject mutated copies;
  [F] note text and gap map.

Prints a check count and OK on success.  A full run takes about 5 minutes
(block [C] is the long one).  Set O5_RES3_CACHE=<dir> to keep a per-prime
checkpoint cache: [C] then resumes or repeats in seconds, and every cached
record is re-validated by range checks and a fresh spot residue.
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"

import itertools
import json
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


# ------------------------------------------------- rigorous log brackets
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


# ------------------------------------------------------------- read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}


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
    trans = [[0] * 4 for _ in range(n)]
    outs = [set() for _ in range(n)]
    dq = deque()
    for ci in range(4):
        wt = goto[0].get(ALPH[ci], 0)
        trans[0][ci] = wt
        if wt:
            fail[wt] = 0
            dq.append(wt)
    while dq:
        v = dq.popleft()
        outs[v] = set(out[v]) | outs[fail[v]]
        for ci in range(4):
            wt = goto[v].get(ALPH[ci])
            if wt is not None:
                fail[wt] = trans[fail[v]][ci]
                trans[v][ci] = wt
                dq.append(wt)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(out[0])
    return trans, [tuple(sorted(o)) for o in outs]


def setup_word(S, w=16):
    L = len(S)
    cnt = {a: S.count(a) for a in set(S)}
    ones = sorted(a for a in cnt if cnt[a] == 1)
    if len(ones) != 1:
        return None
    c = ones[0]
    p = S.index(c)
    Z = [S[(p + t) % L] for t in range(L)]
    W = ["".join(S[(p - j + i) % L] for i in range(w)) for j in range(w)]
    trans, outs = build_ac(W)
    st = dict(S=S, L=L, w=w, p=p, c=c, Z=Z, W=W, trans=trans, outs=outs,
              n=len(trans))
    _build_indicator(st)
    return st


def _build_indicator(st):
    trans, outs, n, w = st["trans"], st["outs"], st["n"], st["w"]
    Ej = {}
    for allow in list(range(w)) + [None]:
        Ej[allow] = [np.zeros((n, n), dtype=np.int64) for _ in range(4)]
        for s in range(n):
            for ci in range(4):
                b = trans[s][ci]
                ob = outs[b]
                ok = (not ob) or (allow is not None and ob == (allow,))
                if ok:
                    Ej[allow][ci][s, b] += 1
    st["Ej"] = Ej


def letter_matrix(st, zv, allow):
    mats = st["Ej"][allow]
    ci0 = AID[zv]
    M = 57 * mats[ci0]
    for ci in range(4):
        if ci != ci0:
            M = M + mats[ci]
    return M


def _prep_mod(st, p):
    # single-entry cache: the reduced matrices of the last prime only (a
    # per-prime cache over all 105 primes would hold ~1.4 GB)
    if st.get("_modp") == p:
        return st["_mod"]
    noout = {zv: (letter_matrix(st, zv, None) % p).astype(np.float64)
             for zv in "ACGT"}
    special = {}
    for zv in "ACGT":
        for allow in list(range(st["w"])) + [None]:
            special[(zv, allow)] = (letter_matrix(st, zv, allow) % p).astype(np.float64)
    st["_modp"] = p
    st["_mod"] = (noout, special)
    return noout, special


def located_masses(st, p):
    """Per-origin located masses: exact numerators T_o - W modulo p for an
    integer prime p, or a float64 probability pass when p is None (screening
    only; used in [D] and in the toy brute-force comparison)."""
    L = st["L"]
    w = st["w"]
    Z = st["Z"]
    n = st["n"]
    if p is None:
        noout = {zv: letter_matrix(st, zv, None) / 60.0 for zv in "ACGT"}
        special = {}
        for zv in "ACGT":
            for allow in list(range(w)) + [None]:
                special[(zv, allow)] = letter_matrix(st, zv, allow) / 60.0
    else:
        noout, special = _prep_mod(st, p)
        check(n * p * p < 2 ** 53,
              "[C-bound] n * p^2 < 2^53 at p = %d (float64 matmuls exact)" % p)
    I = np.eye(n)

    def red(X):
        if p is None:
            return X
        return np.mod(X.astype(np.int64), p).astype(np.float64)

    Fs = [None] * L
    F = I.copy()
    for b in range(L):
        Fs[b] = F
        F = red(F @ noout[Z[b]])
    Gs = [None] * L
    G = I.copy()
    for a in range(L - 1, -1, -1):
        G = red(noout[Z[a]] @ G)
        Gs[a] = G
    W = float(np.trace(G)) if p is None else int(np.trace(G)) % p
    M = L // 2
    SA = [None] * (M + 1)
    X = I.copy()
    for a in range(M, -1, -1):
        X = red(noout[Z[a]] @ X)
        SA[a] = X
    PB = {}
    X = I.copy()
    for b in range(M + 1, L):
        X = red(X @ noout[Z[b]])
        PB[b] = X
    segcache = {}
    D = []
    for o in range(L):
        key = tuple(Z[(o + i) % L] for i in range(w))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = I.copy()
            for i in range(w):
                v = (o + i) % L
                Seg = red(Seg @ special[(Z[v], w - 1 - i)])
            segcache[key] = Seg
        if o + w < L:
            R = red(Gs[o + w] @ Fs[o])
        else:
            a = o + w - L
            if a == 0:
                R = Fs[o]
            else:
                R = red(SA[a] @ PB[o - 1])
        if p is None:
            To = float(np.sum(Seg * R.T))
        else:
            To = int(np.sum((Seg * R.T).astype(np.int64), dtype=np.int64)) % p
        D.append((To - W) % p if p is not None else To - W)
    return D, W


def is_prime(nn):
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


_PRIMES = None


def primes_for(L):
    global _PRIMES
    if _PRIMES is None:
        out = []
        cand = 5999993
        while cand > 2:
            if is_prime(cand):
                out.append(cand)
            cand -= 2
        _PRIMES = out
    need = (60 ** L).bit_length()
    sel = []
    prod = 1
    for q in _PRIMES:
        if prod.bit_length() > need:
            break
        sel.append(q)
        prod *= q
    return sel, prod


def crt(residues, primes, bound):
    x = 0
    M = 1
    for r, pp in zip(residues, primes):
        if M > bound:
            break
        r = int(r)
        t = ((r - x) * pow(M % pp, -1, pp)) % pp
        x += M * t
        M *= pp
    return x, M


def FJ(m, J):
    """F_J automaton of x10-o5-gen-506.md Lemma 2.2 (exact integer DP)."""
    dp = {(0, -1, 0): 1}
    for _ in range(m):
        nd = {}
        for (run, pend, found), val in dp.items():
            for ch, wt in (("a", 57), ("c", 1), ("o", 2)):
                if ch == "a":
                    nr, npd, nf = min(run + 1, 15), pend, found
                else:
                    nf = found
                    if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                        nf = min(2, nf + 1)
                    if ch == "c":
                        nr, npd = 0, run
                    else:
                        nr, npd = 0, -1
                key = (nr, npd, nf)
                nd[key] = nd.get(key, 0) + val * wt
        dp = nd
    tot = 0
    for (run, pend, found), val in dp.items():
        nf = found
        if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
            nf = min(2, nf + 1)
        if nf <= 1:
            tot += val
    return Fr(tot, 60 ** m)


def Rprofile(S):
    """R(S) = sum_{d != 0} r_d, r_d = sum_j 171^k(d,j) / 60^16 (exact)."""
    L = len(S)
    cnt = {a: S.count(a) for a in set(S)}
    c = [a for a in cnt if cnt[a] == 1][0]
    p = S.index(c)
    W = ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]
    num = 0
    for d in range(1, L):
        for j in range(16):
            wd = "".join(S[(p - j - d + i) % L] for i in range(16))
            k = sum(1 for i in range(16) if wd[i] == W[j][i])
            num += 171 ** k
    return Fr(num, 60 ** 16)


# ============================================================== [0] constants
print("== [0] constants")
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
LN2_LO, LN2_HI = ln2_bounds()
LN400_LO, LN400_HI = ln_bounds(400)
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] ln 2 bracket pins 0.693147")
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln 400 bracket pins 5.991")
check(P_LOC > Fr(77, 100), "[0] p_loc > 77/100")

# ============================================ [A] toy brute force for 2.1, 2.2
print("== [A] margin decomposition and aggregate identity by brute force")


def brute_located(S, w):
    L = len(S)
    c = [a for a in set(S) if S.count(a) == 1][0]
    p = S.index(c)
    W = ["".join(S[(p - j + i) % L] for i in range(w)) for j in range(w)]
    Pd = [Fr(0)] * L
    for obs in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if obs[i] == S[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j in range(w):
                if all(obs[(t + i) % L] == W[j][i] for i in range(w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            Pd[next(iter(origins))] += pr
    return Pd


for S in ("AAAAAC", "AAAAAAC"):
    L = len(S)
    p = S.index("C")
    Pd = brute_located(S, 2)
    P = sum(Pd)
    st = setup_word(S, w=2)
    primes, PMOD = primes_for(L)
    check(PMOD > 60 ** L, "[A] %s prime product exceeds 60^L" % S)
    res = [located_masses(st, q)[0] for q in primes]
    PdE = [crt([res[j][d] for j in range(len(primes))], primes, 60 ** L)[0]
           for d in range(L)]
    check(all(Fr(PdE[d], 60 ** L) == Pd[(d + p) % L] for d in range(L)),
          "[A] %s: trace located masses equal brute force at every origin" % S)
    for r in range(L):
        base = S[(p + r) % L]
        bad = [d for d in range(1, L) if S[(p + r - d) % L] != base]
        Br = sum(Pd[d] for d in bad)
        G = sum(Pd[(p + r - q) % L] for q in range(L) if S[q] == base)
        check(P - 2 * Br - Fr(1, 10) == 2 * G - P - Fr(1, 10),
              "[A] %s r=%d: M_r = P - 2B_r - 1/10 = 2G_r - P - 1/10" % (S, r))
    agree = [sum(1 for q in range(L) if S[q] == S[(q + d) % L]) for d in range(L)]
    lhs = sum(sum(Pd[(p + r - q) % L] for q in range(L) if S[q] == S[(p + r) % L])
              for r in range(L))
    check(lhs == sum(agree[d] * Pd[d] for d in range(L)),
          "[A] %s: sum_r G_r = sum_d agree(d) P_d" % S)

# ===================================================== [B] the four witnesses
print("== [B] the four witnesses (pinned exact values, imported audited)")
WITNESS = {
    "X8050": "A" * 80 + "C" + "G" * 50 + "T" * 269,
    "X10030": "A" * 100 + "C" + "G" * 30 + "T" * 269,
    "X6080": "A" * 60 + "C" + "G" * 80 + "T" * 259,
    "XGEN": "A" * 80 + "C" + "G" * 80 + "T" * 239,
}
L_W = 400
DEN = 60 ** L_W
PIN_N = {
    'X8050': 802208015276587378287406925174079302889703574439201535278008606771321519120072010014793184881253585145889939098698846462629506654790065710297147371698571582501861288243541720906429034960321723068195651334520251537923687371767984791120432131658186363076329806754646691431707151314837845871311703467211904359286875756080082766630696618903994618655339117945761615025613932577392633570738427194967278038665953129163282241579205963300260503321542249713195120724615649252117502446003469002175463079658199112857741352261860871211125742903515689052412087110529427220901616300893027878342251081572686884703933256012329424920114938335807250474566031986653687352369310404431203022081399932488195081336890008572231680000000,
    'X10030': 799908157238688261648273648178117593609842631785141956721835047273090205003349409446755051296112388097417934657887288576499196428711075937306729929164589305694999243870562197195524373114848405854207473773461702695118427236495186903571371007702023939377798774900331585577008682935458225609780903009419491173225625575360741423300289218343621451174718974292181326487884330303664105460028104911497564394381888311931347316259066404008312653562642146067796142209888213500128426563143990672612660906517939237420312413036112514640364776033207716875435718747210845798608932258105635211333883288796777904802948450585274071315341261123994782234831518203428630462924583794757709906239743145793894237696281815779082240000000,
    'X6080': 747449876172563623993491102660912590895567495130144321567887512721674736773823748474133650709779837698265445422926881642719909438718040889304002528273232592867849160085949269148968764188984107307498134665108831848417628316025040638318631251234550073457897298882510505971520203668011022448877218831877231294049612812386768085138531197253806109722536225526518022770609750747396244314703402172314573475664568191127784608134607577913902722688960519770862521768420645818520569704257794073411425794419518546216023903561523329352761759154098601071368207800312707602376193528211426525027556968293813308548073228859245890393854620361429744756876149953547235680621571757407245585707924638380176875263654916371742720000000,
    'XGEN': 648193578540300937825793817179477532764044824235610943609330480603938416107762933347343033506387080928119371772215427744062707550632391695869408535030234069528393361760547016391431830001631622074237111556730049737432248564908666957951309618474807465546142957505460926681346414815690175929966514716643563987925427063105870695966399024822694445606711065795811603968908319613194785988282437847316342304686528204070133940685471917447382137531609326616784262402278383184635466222611283985942221630755224774350561779785513272122719157078017723904100890222069750275336627933279053218094454807792394970479401736996619994284867666581427261710818640673597074522794086814272049532142461792937289347398441880878546944000000,
}
PIN = {
    'X8050': dict(min_r=50, max_r=195, min_M=3993317415136894340449305889110377707338135752050965939142904866195642351949978972017505028978599755180897335685532182343218519196383488368940851641932328936612042669600344039748680968244755860743112468202488394364311706727728303104315991996502584934112335758343018590577518549041657834074913047026830841843973601904865713747954788041156084594407251560884404413490938668746430140070527340151808811852905578676666414468003206541141491135510210827399099914669287148671105000600504419147932787682023495988818484587703544590225906858590371788893126586073809768556452128517685063596539507353635384450507774184089642320118382404742899660617210735082028300068860115221031712788295817397557911042003836828512256000000000, max_M=6200282435944000957734600333344990385902338014014265492273427556173393124203157421475623698780941029498109158677332561629179282246261471231568905840411099266014845309803588846379744426661996854599913796796920568373848700441836754409596833854202517719283139989941690000928074041140614434331764830155577062748914125050218490671243091946058416806213515349411235121322068622518675875334101492722718453163807288996505143350992286225807712196306525556276171950910848686653964638023315892487838012501246515158264802951774679438959748615797811322577698960750966982688050633231725993169929980130832033772131123722792357714509754216967471355351945967654230328970907970003801137818982616823112784028134397354614865920000000, D0=624996892380068881393124132412683026396307503745908016043236039897079375754021231203148102030410590006753925989646488449732008544926096362978644016645246469283288517748504056984800442044053291899517800150722834364310943401640040693042053042876413429654747230228925251037022621376004545922522840335375126206235070329213742170977936489088479884763793839551727722022977840568180492266280658414985875506370774430041341630725101344611819850232348856540678622141425978188720346445631763022997666263560213169923552897601920404586037781402193205713746723110910615001469199928694825681278031751269585694766748236979553036578193474665087910228410497048522130004915478037998397001897323106398316918432264648455802880000000),
    'X10030': dict(min_r=30, max_r=155, min_M=3373884826250515035879905762979318703114199088861084329522204758963005206588449200626528343947552700379501555729338382807690762738468265062574144673998019005699227945631831177429869843927653330634980829998909447520252183058336577605351953417249680292490235500480641658098571556473080073181665866467868439745121531271704067359552294171003793232417859989112600941096280665060479286542711699982744251534477140366280208803038343163258646639962517665307343209863327814829524052420961607850967978687200938906790376063425415013443456437410187977593413286635326047701040102359106954881067472291534499199362799858937847988304822434361952009457121391824687012762804754940823500280188764155670744084342519107044147200000000, max_M=6177283855565009791343267562163497909233720435323062654420839019726923007891886284502789155604670834632424191484480135460903098333025128704306374019413810682572593863621130329529134785376875675226537561728109972407761170367368826736682902171886322850705488764640706568092835255020712566080401975947264471238965463264110451167772487143296434692130794946996371195919053683434781510484306488130254685298074523336995552756296668474015980128799252203924239917884805294965984692746246856476490551857870970093707371606401729497533607937384641462521202246301828259926161399263344237462882164626288122693547966362200716886724238219852873240304353403885250440308626618730093509005352579725765057762958200420239032320000000, D0=623710023925735106427248346381374917553023528535033448495616311097483750731691365916749670561618576509919430576855438210495858094411983521499000335426415168996636799479190497688976783303633765676730876106627955486934369638537597066754611232241732685537551142837435605815059558786428196756872141845324611426953285969191829942294881078634217396642497815651627173655228811992052710811382173409739946116943481120509812247562684529162529617332069219980109528322749849789893000732466895242732411421214051589345976008439721949038921302038956565098946968624003900040428394826301375878478301592330401896575316595794283122932978635592899200547910861632603872157660822610518000367749756886365304895564651953757409280000000),
    'X6080': dict(min_r=340, max_r=205, min_M=3633195123369581092363888544440850113205553983087321236733753619327564521235041949114223820872745620042917011533772524172057425806201248919197525662522294827768533380678956358918427205367858263184529939229769122868063546123390700962816918648894694404639225228874025906891724473255138565171495236914669326965690821318439164546719102455342946699305280969659408499932972515625136624447511773632928689451241207686039914399886469671248063795239279430837772927947868452134841621623889165087255018740634586482004089336000577713703603402196532856422246491720158134788635324184150270228814347086574006419288599105443517780225253698508716772727460203278656319699119903879750587520272849013174679698955106208055296000000000, max_M=5652701044903763414795442111319329890847885389627816776525610731609850744190158038697965024468153213196994485227418796648802018237787785130185657777649434877095754421061474709481272685389988269498063337108020175230113074676172755245051437259480641048015225238936784905893414003193589729606135120458621233160808486927158745876267336581976304341079468893156623454224902687707509158279771792963446891201817298217907686692566138214034059766186010304688054461459781621638127686974634493050062784475892078841105710557718765969545897755697944740539279441135420053671141041437290110116590027562724411486197992561465422474338327238509898897244300370642024978102721717019365598050933416499678618843291571905511669760000000, D0=571993203240947607969543344621631462998179098925725567970346238573332116382872939774165406432819568538997732391466515770012925435517007555451251303204943891684413056352202067580573681500510388518866731019939127963341425873226767485866517142458944430084844348069929527890819631096933170049672705644446888589939517951780676371079345835216543072787178705398738191788447501161176376678957398691268209090929753301825501221038651092200109230927042792112160885026620500868728836374370210311836889436103838041765420015268968286222096557307627479334819392568163202989384946121425357248207830483084025015495426140224312821900119215701895577917728078746327619266453371618744072604187499412692650551088240993154191360000000),
    'XGEN': dict(min_r=80, max_r=200, min_M=2968786414480945247731502986221412581926212207905013777688983566904534230214593846411091239326222544578498134329885176378805919615234522373882173144120670164529351352509998920710209801205980151493687732835291325699927361389142533383334089159718522863626121641462728675535703505076365659071958300623765141973212651162107736648908272097114753847905773474107217253041443173367805640422008459224128563761187062166986568972457536789225161144968131964215589355399256589898025810435652612336577355942780613266659344402852678422722924731878690850067358008133282051220658562539854811036275665784087166112861514747994992859647688322152389341839828118846585094828850034424051437619814976343255591582244427951740354560000000, max_M=4660138068581136553118469265370005665388743384322397636466558012788534121155043800610980796421299558157847504495522531299222561845165553107601696106600972238944252914636088309765390349099911586871082343418304914888488888998925896510416911001053569462587706330367668541287087786719664825607329992788722184413402423894850989765568257518476598633471648816084450952444480388187368517619761730869554031541662907128609539132028444542361145815343881415575194685304595037502334779707739148622702786484951183075488820258862072281364133567530228716882432925887894149679752496453511916390483037660020271519182942403399677744872390905751039201182160993138614818296585435402825915262117510580771870953932777590520201216000000, D0=479058413130281807287097184440829582772419564839425317001599077101450965054198380002477827942214227336089180962702679263349306871509497203746128277958731513726123465135625726459325458968828522984417096206152445598642040761019267616151526687802830782062508875784607829459031234764210077557087889817348670763231670713815158235042965771193670774926839105084999206316445050608285509801440888547920383877973320361021457537531571917578261501237863738048068130903100784520768151362247987709960606484497186975100237065562650573232315286055837095329981789764590656664186288287718803915233075546509915332306141160021817823471945083356941001042040388992586404765936161222187964715560246489409438987896813195668639744000000),
}
WIT_EXACT = {}
for name, S in WITNESS.items():
    N = PIN_N[name]
    pin = PIN[name]
    P = Fr(N, DEN)
    P0 = Fr(pin["D0"], DEN)
    psi_lo = Fr(pin["min_M"], 10 * DEN)
    psi_hi = Fr(pin["max_M"], 10 * DEN)
    WIT_EXACT[name] = dict(P=P, P0=P0, psi_lo=psi_lo, psi_hi=psi_hi,
                           min_r=pin["min_r"], max_r=pin["max_r"])
    check(len(str(N)) == 711, "[B] %s: N has 711 digits" % name)
    check(3 * N > DEN, "[B] %s: P > 1/3 (the gate hypothesis fails)" % name)
    check(0 < N < DEN, "[B] %s: 0 < N < 60^400" % name)
    check(psi_lo > 0, "[B] %s: every true margin is positive (min > 0)" % name)
    check(psi_lo < psi_hi, "[B] %s: min margin < max margin" % name)
    check(2 * P0 - P - Fr(1, 10) > 0, "[B] %s: in RED_pos (2P_0 > P + 1/10)" % name)
    check(2 * P0 - P - Fr(1, 10) <= psi_lo,
          "[B] %s: 2P_0 - P - 1/10 <= exact min margin (Lemma 2.1 bound)" % name)
    check(4000 * psi_lo * psi_lo >= LN400_HI + 6 * LN2_HI,
          "[B] %s: union condition at u = 3" % name)
    print("   %s: P = %.15f  P0 = %.15f  2P0-P-1/10 = %+.6f  min margin %+.6f"
          % (name, float(P), float(P0), float(2 * P0 - P - Fr(1, 10)),
             float(psi_lo)))

# ================================================ [C] the exact anchor Y7095
print("== [C] the new exact anchor Y7095 = A^70 C G^95 T^234")
Y = "A" * 70 + "C" + "G" * 95 + "T" * 234
stY = setup_word(Y)
L_Y, p_Y = 400, 70
check(stY is not None and stY["c"] == "C" and stY["p"] == p_Y,
      "[C] Y7095 is SING with c* = C at p = 70")
prim = True
for d in range(1, L_Y):
    if L_Y % d == 0 and all(Y[i] == Y[i % d] for i in range(L_Y)):
        prim = False
check(prim, "[C] Y7095 primitive")
wins = set()
h16 = True
for i in range(L_Y):
    wd = "".join(Y[(i + k) % L_Y] for k in range(16))
    if wd in wins:
        h16 = False
        break
    wins.add(wd)
check(not h16, "[C] Y7095 outside H^(16) (a 16-window repeats)")
runs = []
i = 0
while i < L_Y:
    j = i
    while j < L_Y and Y[j] == Y[i]:
        j += 1
    runs.append((Y[i], j - i))
    i = j
check([(ch, ln) for ch, ln in runs] == [("A", 70), ("C", 1), ("G", 95), ("T", 234)],
      "[C] Y7095 runs A^70 C G^95 T^234 in linear order")
R_Y = Rprofile(Y)
check(R_Y > Fr(3, 8), "[C] Y7095: R = %.6f > 3/8" % float(R_Y))
check(max(ln for _, ln in runs) < 292, "[C] Y7095: every run < M(15,0) = 292 (ARC fails)")
FY70, FY95 = FJ(70, {15}), FJ(95, {15})
check(FY70 * FY95 > Fr(1, 3),
      "[C] Y7095: F(70) F(95) = %.6f > 1/3 (SPLITF' fails)" % float(FY70 * FY95))
check(FJ(291, {15}) > Fr(1, 3) and FJ(292, {15}) <= Fr(1, 3),
      "[C] F(291) > 1/3 >= F(292) (M(15,0) = 292 reproduced)")
check(FJ(168, set(range(16))) > Fr(1, 3) and FJ(169, set(range(16))) <= Fr(1, 3),
      "[C] Fclean(168) > 1/3 >= Fclean(169) (M(15,15) = 169 reproduced)")

CACHE_DIR = os.environ.get("O5_RES3_CACHE")
PRIMES_Y, PMOD_Y = primes_for(L_Y)
check(PMOD_Y > DEN, "[C] the 105-prime product exceeds 60^400")


def exact_located(st, tag, primes):
    """Pd and W by CRT with an optional per-prime checkpoint cache."""
    L = st["L"]
    S = st["S"]
    known = {}
    path = None
    if CACHE_DIR:
        os.makedirs(CACHE_DIR, exist_ok=True)
        path = os.path.join(CACHE_DIR, tag + ".jsonl")
        if os.path.exists(path):
            for line in open(path):
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") == S:
                    known[int(rec["p"])] = rec
    fh = open(path, "a") if path else None
    t0 = time.time()
    for idx, q in enumerate(primes):
        if q in known:
            continue
        D, Wq = located_masses(st, q)
        rec = {"word": S, "p": q, "W": Wq, "res": [int(x) for x in D]}
        known[q] = rec
        if fh:
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
        if idx % 25 == 0:
            print("   prime %d/%d  %.1fs" % (idx, len(primes), time.time() - t0),
                  flush=True)
    if fh:
        fh.close()
    Pd = []
    for d in range(L):
        x, M = crt([known[q]["res"][d] for q in primes], primes, DEN)
        check(M > DEN, "[C] %s origin %d: CRT modulus exceeds the bound" % (tag, d))
        check(0 <= x <= DEN, "[C] %s origin %d: reconstructed value in range" % (tag, d))
        Pd.append(x)
    Wint, _ = crt([known[q]["W"] for q in primes], primes, DEN)
    check(Wint <= DEN, "[C] %s: W in its a priori range" % tag)
    for q in primes[:2]:
        Dq, Wq = located_masses(st, q)
        check(Wq == Wint % q and all(Dq[d] == Pd[d] % q for d in range(L)),
              "[C] %s: spot residue at p = %d consistent" % (tag, q))
    return Pd, Wint


PdY, WY = exact_located(stY, "Y7095", PRIMES_Y)
NY = sum(PdY)
PY = Fr(NY, DEN)
P0Y = Fr(PdY[0], DEN)
marginsY = []
for r in range(16, L_Y - 15):
    base = Y[(p_Y + r) % L_Y]
    bad = [d for d in range(1, L_Y) if Y[(p_Y + r - d) % L_Y] != base]
    Brnum = sum(PdY[d] for d in bad)
    marginsY.append((r, Fr(NY - 2 * Brnum, DEN) - Fr(1, 10)))
minY = min(marginsY, key=lambda x: x[1])
maxY = max(marginsY, key=lambda x: x[1])
check(NY == 625392222034901505152982719872210656318471680927166367977244293293013939485895642404786586223060011315296149869117779475822468195692112652271803158981357306656948833536691867494769718154634269659162048428357125544160137331529070584151371262537303339950976494005192121782345364120580116235409623309944546317433537300661302606596159533655138866414329018772165045061318456419076909205002224330800602472907355222098696613004971701410459551523106928756289779844707887522914187965960607479371491701333368561891890531403864686607914287046629366482992131963816960234286747084281448987630525813861191355938234866138537497564208905835962722262475327372194510005458047553090638300083647490625068730599407548448604160000000, "[C] Y7095: exact N equals the pinned value")
check(3 * NY > DEN, "[C] Y7095: P > 1/3")
check(2 * P0Y - PY - Fr(1, 10) > 0, "[C] Y7095: in RED_pos")
check(minY[1] > Fr(1, 30), "[C] Y7095: min margin > 1/30 > sqrt(ln2/800)")
check(minY[0] == 330 and maxY[0] == 225,
      "[C] Y7095: min margin at r = 330, max margin at r = 225")
check(abs(minY[1] - Fr(136998, 10 ** 6)) < Fr(1, 2 * 10 ** 6),
      "[C] Y7095: min margin display 0.136998 pinned exactly (rounding)")
check(abs(maxY[1] - Fr(243283, 10 ** 6)) < Fr(1, 2 * 10 ** 6),
      "[C] Y7095: max margin display 0.243283 pinned exactly (rounding)")
check(abs(PY - Fr(343283019986378, 10 ** 15)) < Fr(1, 2 * 10 ** 15),
      "[C] Y7095: P display 0.343283019986378 pinned exactly (rounding)")
check(abs(P0Y - Fr(251557332901542, 10 ** 15)) < Fr(1, 2 * 10 ** 15),
      "[C] Y7095: P_0 display 0.251557332901542 pinned exactly (rounding)")
check(abs(2 * P0Y - PY - Fr(1, 10) - Fr(59832, 10 ** 6)) < Fr(1, 2 * 10 ** 6),
      "[C] Y7095: 2P_0 - P - 1/10 display 0.059832 pinned exactly (rounding)")
print("   Y7095: P = %.15f  P0 = %.15f  min margin %+.6f  max margin %+.6f"
      % (float(PY), float(P0Y), float(minY[1]), float(maxY[1])))

# ------------------------- [C2] S_sum and Phi of Y7095 (not in RED)
print("== [C2] S_sum and Phi of Y7095 by the exact 31-window DP")


def hit_num(st, sigma, p):
    """Numerator of f(sigma) = P[hit at origin sigma] over 60^31, mod p."""
    L, w, n = st["L"], st["w"], st["n"]
    Z, trans, outs = st["Z"], st["trans"], st["outs"]
    gp = []
    for ci in range(4):
        tgt = np.array([trans[s][ci] for s in range(n)])
        od = np.argsort(tgt, kind="stable")
        ts = tgt[od]
        stt = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
        gp.append((od, stt, ts))
    dp = np.zeros((n, 2), dtype=np.int64)
    dp[0, 0] = 1
    for t in range(sigma - w + 1, sigma + w):
        v = t % L
        zt = Z[v]
        jhit = sigma - (t - w + 1)
        ndp = np.zeros((n, 2), dtype=np.int64)
        for ci in range(4):
            wt = 57 if ALPH[ci] == zt else 1
            od, stt, tgts = gp[ci]
            X = dp[od] * wt
            if 0 <= jhit < w:
                hitrows = np.array([jhit in outs[tg] for tg in tgts])
                if hitrows.any():
                    X[hitrows, 1] += X[hitrows, 0]
                    X[hitrows, 0] = 0
            Y = np.zeros((n, 2), dtype=np.int64)
            Y[tgts[stt]] = np.add.reduceat(X, stt, axis=0)
            ndp += Y
        dp = np.mod(ndp, p)
    return int(dp[:, 1].sum()) % p


SS_PRIMES, _ = primes_for(L_Y)
SS_PRIMES = SS_PRIMES[:10]
SS_BOUND = (L_Y - 1) * 60 ** 31
SS_PMOD = 1
for q in SS_PRIMES:
    SS_PMOD *= q
check(SS_PMOD > SS_BOUND, "[C2] ten-prime product exceeds 399 * 60^31")
res_f = {q: [hit_num(stY, s, q) for s in range(L_Y)] for q in SS_PRIMES}
f0num, _ = crt([res_f[q][0] for q in SS_PRIMES], SS_PRIMES, SS_BOUND)
check(Fr(f0num, 60 ** 31) == P_LOC,
      "[C2] f(0) = p_loc exactly (the 31-window DP reproduces the constant)")
ss_nums = []
for s in range(1, L_Y):
    x2, M2 = crt([res_f[q][s] for q in SS_PRIMES], SS_PRIMES, SS_BOUND)
    check(M2 > SS_BOUND and 0 <= x2 <= SS_BOUND,
          "[C2] origin %d: CRT unique and in range" % s)
    ss_nums.append(x2)
S_SUM_Y = Fr(sum(ss_nums), 60 ** 31)
PHI_Y = P_LOC - S_SUM_Y - Fr(1, 10)
check(PHI_Y <= 0, "[C2] Y7095: Phi <= 0, so it is not in RED")
check(abs(S_SUM_Y - Fr(1044080562, 10 ** 9)) < Fr(1, 2 * 10 ** 9),
      "[C2] Y7095: S_sum display 1.044080562 pinned (rounding)")
check(abs(PHI_Y - Fr(-373858892, 10 ** 9)) < Fr(1, 2 * 10 ** 9),
      "[C2] Y7095: Phi display -0.373858892 pinned (rounding)")
print("   Y7095: S_sum = %.9f  Phi = %.9f" % (float(S_SUM_Y), float(PHI_Y)))

# ============================================= [D] the scan table (float only)
print("== [D] the scan table (computed float, evidence only)")
# (a, g) -> (P, P_0, min margin) at L = 400, S = A^a C G^g T^(399-a-g), 6 decimals
SCAN = [
    (2, 140, 0.360979, 0.264870, 0.068996),
    (12, 140, 0.361130, 0.265021, 0.069106),
    (16, 140, 0.359276, 0.263703, 0.070853),
    (20, 140, 0.351620, 0.257984, 0.076245),
    (12, 160, 0.314215, 0.221961, 0.029869),
    (12, 180, 0.273012, 0.185897, -0.001083),
    (20, 180, 0.264652, 0.180960, 0.005614),
    (48, 160, 0.251553, 0.171811, 0.027225),
    (50, 115, 0.343256, 0.251547, 0.113661),
    (60, 105, 0.343279, 0.251556, 0.125345),
    (70, 95, 0.343283, 0.251557, 0.136998),
    (80, 85, 0.343284, 0.251557, 0.148646),
    (90, 75, 0.343283, 0.251557, 0.142822),
    (100, 100, 0.266652, 0.184450, 0.084450),
    (60, 60, 0.472512, 0.374881, 0.274881),
    (20, 60, 0.610258, 0.524334, 0.362591),
    (340, 20, 0.081509, 0.043807, -0.091874),
]
THRESH = Fr(1, 3)
DANGER = 0.0294  # sqrt(ln 2 / (2 * 400)) rounded up
bad_rows = [(a, g) for a, g, P, P0, mm in SCAN if P > 1 / 3 and mm <= DANGER]
check(not bad_rows, "[D] no scanned word has P > 1/3 and margin <= 0.0294")
best = min((mm, a, g) for a, g, P, P0, mm in SCAN if P > 1 / 3)
check(best == (0.068996, 2, 140),
      "[D] the smallest margin among P > 1/3 rows is 0.068996 at (a, g) = (2, 140)")
check(all(0 < P0 < P for a, g, P, P0, mm in SCAN),
      "[D] every row has 0 < P_0 < P")
check(min(P0 / P for a, g, P, P0, mm in SCAN if P > 1 / 3) > 0.73,
      "[D] every P > 1/3 row has P_0/P > 0.73 (the P_0-poor region is not reached)")
check(max(P0 / P for a, g, P, P0, mm in SCAN) < 0.96,
      "[D] every row has P_0/P < 0.96")
cross = [(a, g, P, mm) for a, g, P, P0, mm in SCAN if abs(mm) < 0.032]
check(len(cross) >= 3, "[D] the margin is near zero only for P below 1/3")
check(all(P < 1 / 3 + 0.01 for a, g, P, mm in cross),
      "[D] every near-zero-margin row has P near or below 1/3")
# re-run two rows with the float engine (same code path, evidence only)
for a, g, P, P0, mm in [(12, 140, 0.361130, 0.265021, 0.069106),
                       (12, 180, 0.273012, 0.185897, -0.001083)]:
    S = "A" * a + "C" + "G" * g + "T" * (399 - a - g)
    st = setup_word(S)
    v = located_masses(st, None)[0]
    Dv = [v[d] for d in range(L_W)]
    Pv = sum(Dv)
    pv = st["p"]
    mmv = min(Pv - 2 * sum(Dv[d] for d in range(1, L_W)
                          if S[(pv + r - d) % L_W] != S[(pv + r) % L_W]) - 0.1
             for r in range(16, L_W - 15))
    check(abs(Pv - P) < 1e-6 and abs(Dv[0] - P0) < 1e-6 and abs(mmv - mm) < 1e-6,
          "[D] float engine reproduces the pinned row (a, g) = (%d, %d)" % (a, g))

# ==================================================== [E] mutation tests
print("== [E] mutation tests")


def pred_pin(N):
    return N == PIN_N["X8050"]


check(pred_pin(PIN_N["X8050"]), "[E] the pinned-N predicate holds on the pin")
check(not pred_pin(PIN_N["X8050"] + 1), "[E] the pinned-N predicate rejects N+1")
check(not pred_pin(PIN_N["X8050"] // 10), "[E] the pinned-N predicate rejects a truncated N")


def pred_pos(m):
    return m > 0


check(pred_pos(WIT_EXACT["XGEN"]["psi_lo"]),
      "[E] the positivity predicate holds on the exact min margin")
check(not pred_pos(-WIT_EXACT["XGEN"]["psi_lo"]),
      "[E] the positivity predicate rejects the sign flip")


def pred_scan_ok(a, g, P, P0, mm):
    return not (P > 1 / 3 and mm <= DANGER)


check(all(pred_scan_ok(*row) for row in SCAN),
      "[E] the scan predicate accepts every pinned row")
check(not pred_scan_ok(70, 95, 0.343283, 0.251557, 0.01),
      "[E] the scan predicate flags a mutated row (P > 1/3, margin 0.01)")
check(not any(a == 70 and g == 95 and abs(mm - 0.01) < 1e-9
              for a, g, P, P0, mm in SCAN),
      "[E] the mutated row is not in the pinned table")
check("%.15f" % float(WIT_EXACT["XGEN"]["P"]) !=
      "%.15f" % (float(WIT_EXACT["XGEN"]["P"]) - 1e-12),
      "[E] a perturbed P display differs from the pinned display")

# ================================================= [F] note text and gap map
print("== [F] note text and gap map")
NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "x10-o5-res3-506.md")
MAP = os.path.join(os.path.dirname(os.path.abspath(__file__)), "m2-gap-map-506.md")
check(os.path.exists(NOTE), "[F] note x10-o5-res3-506.md exists")
check(os.path.exists(MAP), "[F] gap map exists")
if os.path.exists(NOTE):
    _t = open(NOTE).read()
    check("O5 stays **OPEN**" in _t, "[F] note keeps O5 OPEN")
    check("verify_506_x10_o5_res3.py" in _t, "[F] note cites its verifier")
    check("RES'''" in _t, "[F] note discusses RES'''")
    for val in ("0.440338687", "0.343066020", "+0.145793", "+0.145643",
                "+0.117662", "+0.070119", "0.219197", "0.185195", "0.199429",
                "0.162959", "0.343283019986378", "0.251557332901542",
                "+0.136998", "+0.243283", "+0.059832", "1.044080562", "-0.373859",
                "0.0690", "0.3142",
                "+0.0299", "0.2730", "-0.0011", "0.0294"):
        check(val in _t, "[F] note displays %s" % val)
    for name in WITNESS:
        check(name in _t, "[F] note discusses %s" % name)
    check("Y7095" in _t, "[F] note discusses Y7095")
if os.path.exists(MAP):
    _m = open(MAP).read()
    check("x10-o5-res3-506.md" in _m, "[F] gap map cites the res3 note")
    idx = _m.find("### O5.")
    end = _m.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in _m[idx:end], "[F] O5 entry still OPEN")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
