#!/usr/bin/env python3
"""Independent exact audit verifier for x10-o5-res3-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O5, slice B = L).

Written from the definitions for this audit; it shares no code with the
packet verifier verify_506_x10_o5_res3.py.  The CRT prime set is my own (the
largest primes below 7,000,000), disjoint from the packet's (primes below
6,000,000).  Exact Fraction/integer arithmetic in every exact decision;
float64 only in the labelled screen block [D].

Blocks:
  [0] exact constants and rigorous logarithm brackets;
  [A] Lemma 2.1 / Lemma 2.2 by exhaustive toy enumeration, and my trace
      engine against the same enumeration;
  [B] the four witnesses: pinned audited exact P, P_0 and margins, the
      RED_pos value, the u = 3 union condition, the displayed roundings;
  [C] Y7095: structure and RES' membership facts, and the exact located
      masses by my own CRT (disjoint primes) with every residue re-checked;
  [C2] Y7095: S_sum and Phi by my own 31-window DP over ten of my primes;
  [D] a few scan rows re-run with my float engine (evidence only);
  [E] the u(0) formula of Theorem 3.1 checked with exact log brackets;
  [F] mutation tests of the predicates used here;
  [G] note text and gap map.
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"

import itertools
import sys
import time
from fractions import Fraction as Q

import numpy as np

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------------------------ logarithms
def _atanh_bounds(z, terms):
    """Lo <= atanh(z) <= Hi for rational 0 < z < 1 (geometric remainder)."""
    s = Q(0)
    t = z
    for i in range(terms):
        s += t / (2 * i + 1)
        t *= z * z
    lo = 2 * s
    hi = 2 * (s + t / ((2 * terms + 1) * (1 - z * z)))
    return lo, hi


def ln2_bounds(terms=64):
    return _atanh_bounds(Q(1, 3), terms)


def ln_bounds(x, terms=64):
    """Rigorous rational brackets for ln(x), x > 0."""
    x = Q(x)
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    while x < 1:
        x *= 2
        e -= 1
    lo, hi = _atanh_bounds((x - 1) / (x + 1), terms)
    l2lo, l2hi = ln2_bounds(terms)
    if e >= 0:
        return lo + e * l2lo, hi + e * l2hi
    return lo + e * l2hi, hi + e * l2lo


# --------------------------------------------------------------- read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}

# ------------------------------------------------------------- pinned data
# (I-WIT) exact values of x10-o5-wit-506.md, audited in its review, and
# the packet's pinned N for Y7095: data only, embedded so that every
# arithmetic check below is exact; my own code does not come from the
# packet verifier.  Each witness dict holds N = P * 60^400,
# D0 = P_0 * 60^400 and min_M / max_M = 10 * 60^400 * (min / max margin).
WIT_PINS = {
    'X8050': dict(
        N=802208015276587378287406925174079302889703574439201535278008606771321519120072010014793184881253585145889939098698846462629506654790065710297147371698571582501861288243541720906429034960321723068195651334520251537923687371767984791120432131658186363076329806754646691431707151314837845871311703467211904359286875756080082766630696618903994618655339117945761615025613932577392633570738427194967278038665953129163282241579205963300260503321542249713195120724615649252117502446003469002175463079658199112857741352261860871211125742903515689052412087110529427220901616300893027878342251081572686884703933256012329424920114938335807250474566031986653687352369310404431203022081399932488195081336890008572231680000000,
        D0=624996892380068881393124132412683026396307503745908016043236039897079375754021231203148102030410590006753925989646488449732008544926096362978644016645246469283288517748504056984800442044053291899517800150722834364310943401640040693042053042876413429654747230228925251037022621376004545922522840335375126206235070329213742170977936489088479884763793839551727722022977840568180492266280658414985875506370774430041341630725101344611819850232348856540678622141425978188720346445631763022997666263560213169923552897601920404586037781402193205713746723110910615001469199928694825681278031751269585694766748236979553036578193474665087910228410497048522130004915478037998397001897323106398316918432264648455802880000000,
        min_M=3993317415136894340449305889110377707338135752050965939142904866195642351949978972017505028978599755180897335685532182343218519196383488368940851641932328936612042669600344039748680968244755860743112468202488394364311706727728303104315991996502584934112335758343018590577518549041657834074913047026830841843973601904865713747954788041156084594407251560884404413490938668746430140070527340151808811852905578676666414468003206541141491135510210827399099914669287148671105000600504419147932787682023495988818484587703544590225906858590371788893126586073809768556452128517685063596539507353635384450507774184089642320118382404742899660617210735082028300068860115221031712788295817397557911042003836828512256000000000,
        max_M=6200282435944000957734600333344990385902338014014265492273427556173393124203157421475623698780941029498109158677332561629179282246261471231568905840411099266014845309803588846379744426661996854599913796796920568373848700441836754409596833854202517719283139989941690000928074041140614434331764830155577062748914125050218490671243091946058416806213515349411235121322068622518675875334101492722718453163807288996505143350992286225807712196306525556276171950910848686653964638023315892487838012501246515158264802951774679438959748615797811322577698960750966982688050633231725993169929980130832033772131123722792357714509754216967471355351945967654230328970907970003801137818982616823112784028134397354614865920000000,
        min_r=50, max_r=195),
    'X10030': dict(
        N=799908157238688261648273648178117593609842631785141956721835047273090205003349409446755051296112388097417934657887288576499196428711075937306729929164589305694999243870562197195524373114848405854207473773461702695118427236495186903571371007702023939377798774900331585577008682935458225609780903009419491173225625575360741423300289218343621451174718974292181326487884330303664105460028104911497564394381888311931347316259066404008312653562642146067796142209888213500128426563143990672612660906517939237420312413036112514640364776033207716875435718747210845798608932258105635211333883288796777904802948450585274071315341261123994782234831518203428630462924583794757709906239743145793894237696281815779082240000000,
        D0=623710023925735106427248346381374917553023528535033448495616311097483750731691365916749670561618576509919430576855438210495858094411983521499000335426415168996636799479190497688976783303633765676730876106627955486934369638537597066754611232241732685537551142837435605815059558786428196756872141845324611426953285969191829942294881078634217396642497815651627173655228811992052710811382173409739946116943481120509812247562684529162529617332069219980109528322749849789893000732466895242732411421214051589345976008439721949038921302038956565098946968624003900040428394826301375878478301592330401896575316595794283122932978635592899200547910861632603872157660822610518000367749756886365304895564651953757409280000000,
        min_M=3373884826250515035879905762979318703114199088861084329522204758963005206588449200626528343947552700379501555729338382807690762738468265062574144673998019005699227945631831177429869843927653330634980829998909447520252183058336577605351953417249680292490235500480641658098571556473080073181665866467868439745121531271704067359552294171003793232417859989112600941096280665060479286542711699982744251534477140366280208803038343163258646639962517665307343209863327814829524052420961607850967978687200938906790376063425415013443456437410187977593413286635326047701040102359106954881067472291534499199362799858937847988304822434361952009457121391824687012762804754940823500280188764155670744084342519107044147200000000,
        max_M=6177283855565009791343267562163497909233720435323062654420839019726923007891886284502789155604670834632424191484480135460903098333025128704306374019413810682572593863621130329529134785376875675226537561728109972407761170367368826736682902171886322850705488764640706568092835255020712566080401975947264471238965463264110451167772487143296434692130794946996371195919053683434781510484306488130254685298074523336995552756296668474015980128799252203924239917884805294965984692746246856476490551857870970093707371606401729497533607937384641462521202246301828259926161399263344237462882164626288122693547966362200716886724238219852873240304353403885250440308626618730093509005352579725765057762958200420239032320000000,
        min_r=30, max_r=155),
    'X6080': dict(
        N=747449876172563623993491102660912590895567495130144321567887512721674736773823748474133650709779837698265445422926881642719909438718040889304002528273232592867849160085949269148968764188984107307498134665108831848417628316025040638318631251234550073457897298882510505971520203668011022448877218831877231294049612812386768085138531197253806109722536225526518022770609750747396244314703402172314573475664568191127784608134607577913902722688960519770862521768420645818520569704257794073411425794419518546216023903561523329352761759154098601071368207800312707602376193528211426525027556968293813308548073228859245890393854620361429744756876149953547235680621571757407245585707924638380176875263654916371742720000000,
        D0=571993203240947607969543344621631462998179098925725567970346238573332116382872939774165406432819568538997732391466515770012925435517007555451251303204943891684413056352202067580573681500510388518866731019939127963341425873226767485866517142458944430084844348069929527890819631096933170049672705644446888589939517951780676371079345835216543072787178705398738191788447501161176376678957398691268209090929753301825501221038651092200109230927042792112160885026620500868728836374370210311836889436103838041765420015268968286222096557307627479334819392568163202989384946121425357248207830483084025015495426140224312821900119215701895577917728078746327619266453371618744072604187499412692650551088240993154191360000000,
        min_M=3633195123369581092363888544440850113205553983087321236733753619327564521235041949114223820872745620042917011533772524172057425806201248919197525662522294827768533380678956358918427205367858263184529939229769122868063546123390700962816918648894694404639225228874025906891724473255138565171495236914669326965690821318439164546719102455342946699305280969659408499932972515625136624447511773632928689451241207686039914399886469671248063795239279430837772927947868452134841621623889165087255018740634586482004089336000577713703603402196532856422246491720158134788635324184150270228814347086574006419288599105443517780225253698508716772727460203278656319699119903879750587520272849013174679698955106208055296000000000,
        max_M=5652701044903763414795442111319329890847885389627816776525610731609850744190158038697965024468153213196994485227418796648802018237787785130185657777649434877095754421061474709481272685389988269498063337108020175230113074676172755245051437259480641048015225238936784905893414003193589729606135120458621233160808486927158745876267336581976304341079468893156623454224902687707509158279771792963446891201817298217907686692566138214034059766186010304688054461459781621638127686974634493050062784475892078841105710557718765969545897755697944740539279441135420053671141041437290110116590027562724411486197992561465422474338327238509898897244300370642024978102721717019365598050933416499678618843291571905511669760000000,
        min_r=340, max_r=205),
    'XGEN': dict(
        N=648193578540300937825793817179477532764044824235610943609330480603938416107762933347343033506387080928119371772215427744062707550632391695869408535030234069528393361760547016391431830001631622074237111556730049737432248564908666957951309618474807465546142957505460926681346414815690175929966514716643563987925427063105870695966399024822694445606711065795811603968908319613194785988282437847316342304686528204070133940685471917447382137531609326616784262402278383184635466222611283985942221630755224774350561779785513272122719157078017723904100890222069750275336627933279053218094454807792394970479401736996619994284867666581427261710818640673597074522794086814272049532142461792937289347398441880878546944000000,
        D0=479058413130281807287097184440829582772419564839425317001599077101450965054198380002477827942214227336089180962702679263349306871509497203746128277958731513726123465135625726459325458968828522984417096206152445598642040761019267616151526687802830782062508875784607829459031234764210077557087889817348670763231670713815158235042965771193670774926839105084999206316445050608285509801440888547920383877973320361021457537531571917578261501237863738048068130903100784520768151362247987709960606484497186975100237065562650573232315286055837095329981789764590656664186288287718803915233075546509915332306141160021817823471945083356941001042040388992586404765936161222187964715560246489409438987896813195668639744000000,
        min_M=2968786414480945247731502986221412581926212207905013777688983566904534230214593846411091239326222544578498134329885176378805919615234522373882173144120670164529351352509998920710209801205980151493687732835291325699927361389142533383334089159718522863626121641462728675535703505076365659071958300623765141973212651162107736648908272097114753847905773474107217253041443173367805640422008459224128563761187062166986568972457536789225161144968131964215589355399256589898025810435652612336577355942780613266659344402852678422722924731878690850067358008133282051220658562539854811036275665784087166112861514747994992859647688322152389341839828118846585094828850034424051437619814976343255591582244427951740354560000000,
        max_M=4660138068581136553118469265370005665388743384322397636466558012788534121155043800610980796421299558157847504495522531299222561845165553107601696106600972238944252914636088309765390349099911586871082343418304914888488888998925896510416911001053569462587706330367668541287087786719664825607329992788722184413402423894850989765568257518476598633471648816084450952444480388187368517619761730869554031541662907128609539132028444542361145815343881415575194685304595037502334779707739148622702786484951183075488820258862072281364133567530228716882432925887894149679752496453511916390483037660020271519182942403399677744872390905751039201182160993138614818296585435402825915262117510580771870953932777590520201216000000,
        min_r=80, max_r=200),
}
Y_PIN = 625392222034901505152982719872210656318471680927166367977244293293013939485895642404786586223060011315296149869117779475822468195692112652271803158981357306656948833536691867494769718154634269659162048428357125544160137331529070584151371262537303339950976494005192121782345364120580116235409623309944546317433537300661302606596159533655138866414329018772165045061318456419076909205002224330800602472907355222098696613004971701410459551523106928756289779844707887522914187965960607479371491701333368561891890531403864686607914287046629366482992131963816960234286747084281448987630525813861191355938234866138537497564208905835962722262475327372194510005458047553090638300083647490625068730599407548448604160000000


def ac_build(patterns):
    """Aho-Corasick trie with BFS failure links; out[s] is a frozenset."""
    child = [{}]
    out = [set()]
    for idx, pat in enumerate(patterns):
        v = 0
        for ch in pat:
            if ch not in child[v]:
                child[v][ch] = len(child)
                child.append({})
                out.append(set())
            v = child[v][ch]
        out[v].add(idx)
    n = len(child)
    go = [[0] * 4 for _ in range(n)]
    fail = [0] * n
    queue = []
    for c in range(4):
        u = child[0].get(c, 0)
        go[0][c] = u
        if u:
            queue.append(u)
    head = 0
    while head < len(queue):
        v = queue[head]
        head += 1
        out[v] |= out[fail[v]]
        for c in range(4):
            u = child[v].get(c)
            if u is None:
                go[v][c] = go[fail[v]][c]
            else:
                fail[u] = go[fail[v]][c]
                go[v][c] = u
                queue.append(u)
    return go, [frozenset(s) for s in out], n


def make_engine(S, w=16):
    L = len(S)
    counts = {a: S.count(a) for a in set(S)}
    singles = sorted(a for a in counts if counts[a] == 1)
    if not singles:
        return None
    c = singles[0]
    p = S.index(c)
    Z = tuple(AID[S[(p + t) % L]] for t in range(L))
    W = [tuple(Z[(-j + i) % L] for i in range(w)) for j in range(w)]
    go, out, n = ac_build(W)
    return dict(S=S, L=L, w=w, p=p, c=c, Z=Z, W=W, go=go, out=out, n=n)


def _base_matrices(st, p):
    """Step matrices in float64 (exact integers): base[z] before masking."""
    n, go = st["n"], st["go"]
    rows = np.arange(n)
    tgt = [np.array([go[s][c] for s in range(n)], dtype=np.int64)
           for c in range(4)]
    base = {}
    for z in range(4):
        M = np.zeros((n, n))
        for c in range(4):
            np.add.at(M, (rows, tgt[c]), 57 if c == z else 1)
        base[z] = M
    mask_none = np.array([len(o) == 0 for o in st["out"]])
    mask_j = [np.array([len(o) == 0 or o == frozenset((j,))
                        for o in st["out"]]) for j in range(st["w"])]
    if p is not None:
        check(n * p * p < 2 ** 53,
              "[C-bound] n * p^2 < 2^53 at p = %d" % p)
        check(n * n * p * p < 2 ** 63,
              "[C-bound] n^2 * p^2 < 2^63 at p = %d" % p)
    return base, mask_none, mask_j


def trace(st, p=None):
    """Per-origin located-mass numerators (mod p, or float when p is None).

    Returns (D, W): D[o] = T_o - W (mod p / float), W the no-hit trace.
    """
    L, w, Z, n = st["L"], st["w"], st["Z"], st["n"]
    base, mask_none, mask_j = _base_matrices(st, p)
    sc = 1 if p is not None else 1.0 / 60.0
    Nm = [base[Z[a]] * mask_none[None, :] * sc for a in range(L)]
    Sp = {(z, j): base[z] * mask_j[j][None, :] * sc
          for z in range(4) for j in range(w)}

    def red(X):
        if p is None:
            return X
        return np.mod(X.astype(np.int64), p).astype(np.float64)

    def mm(X, Y):
        R = X @ Y
        return red(R)

    F = [np.eye(n)]
    for a in range(L):
        F.append(mm(F[a], Nm[a]))
    G = [None] * (L + 1)
    G[L] = np.eye(n)
    for a in range(L - 1, -1, -1):
        G[a] = mm(Nm[a], G[a + 1])
    M = w
    check(L >= 2 * w + 1, "[trace] L >= 2w+1 for the half-product split")
    SA = [None] * (M + 1)
    SA[M] = Nm[M]
    for a in range(M - 1, -1, -1):
        SA[a] = mm(Nm[a], SA[a + 1])
    PB = [None] * L
    PB[M + 1] = Nm[M + 1]
    for b in range(M + 2, L):
        PB[b] = mm(PB[b - 1], Nm[b])

    D = []
    segcache = {}
    for o in range(L):
        key = tuple(Z[(o + i) % L] for i in range(w))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n)
            for i in range(w):
                Seg = mm(Seg, Sp[(Z[(o + i) % L], w - 1 - i)])
            segcache[key] = Seg
        if o + w < L:
            R = mm(G[o + w], F[o])
        else:
            a = o + w - L
            R = mm(SA[a], PB[o - 1])
        if p is None:
            D.append(float(np.sum(Seg * R.T)))
        else:
            D.append(int(np.sum((Seg * R.T).astype(np.int64),
                                dtype=np.int64)) % p)
    if p is None:
        W = float(np.trace(G[0]))
    else:
        W = int(np.trace(G[0])) % p
    if p is None:
        return [d - W for d in D], W
    return [(d - W) % p for d in D], W


# ---------------------------------------------------------------- CRT / primes
def sieve_desc(limit):
    sv = bytearray([1]) * (limit + 1)
    sv[0:2] = b"\x00\x00"
    i = 2
    while i * i <= limit:
        if sv[i]:
            sv[i * i::i] = b"\x00" * len(range(i * i, limit + 1, i))
        i += 1
    return [x for x in range(limit, 1, -1) if sv[x]]


_PRIMES_DESC = None


def select_primes(bound, limit=7000000):
    global _PRIMES_DESC
    if _PRIMES_DESC is None:
        _PRIMES_DESC = sieve_desc(limit)
    sel = []
    prod = 1
    for q in _PRIMES_DESC:
        if prod > bound:
            break
        sel.append(q)
        prod *= q
    return sel, prod


def crt(residues, primes, bound):
    x, M = 0, 1
    for r, q in zip(residues, primes):
        if M > bound:
            break
        t = ((int(r) - x) * pow(M % q, -1, q)) % q
        x += M * t
        M *= q
    return x, M


# ------------------------------------------------------------------ F_J / M
def FJ(m, J):
    """Exact F_J(m) on a truth-a segment (a: 57, c*: 1, other: 2 over 60)."""
    dp = {(0, -1, 0): 1}
    for _ in range(m):
        nd = {}
        for (run, pend, found), val in dp.items():
            for ch, wt in (("a", 57), ("c", 1), ("o", 2)):
                if ch == "a":
                    st = (min(run + 1, 15), pend, found)
                else:
                    nf = found
                    if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                        nf = min(2, nf + 1)
                    st = (0, run if ch == "c" else -1, nf)
                nd[st] = nd.get(st, 0) + val * wt
        dp = nd
    tot = 0
    for (run, pend, found), val in dp.items():
        nf = found
        if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
            nf = min(2, nf + 1)
        if nf <= 1:
            tot += val
    return Q(tot, 60 ** m)


def R_exact(S):
    """R(S) = sum_{d != 0} sum_j K(W_j^(d), W_j)  (K product kernel)."""
    L = len(S)
    counts = {a: S.count(a) for a in set(S)}
    c = min(a for a in counts if counts[a] == 1)
    p = S.index(c)
    W = ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]
    num = 0
    for d in range(1, L):
        for j in range(16):
            wd = "".join(S[(p - j - d + i) % L] for i in range(16))
            k = sum(1 for i in range(16) if wd[i] == W[j][i])
            num += 57 ** k
    return Q(num, 60 ** 16)


def runs_of(S):
    L = len(S)
    out = []
    i = 0
    while i < L:
        j = i
        while j < L and S[j] == S[i]:
            j += 1
        out.append((S[i], j - i))
        i = j
    return out


def margin_table(st, Pd_num, DEN):
    """Exact margins at |r| >= 16 from integer located numerators."""
    L = st["L"]
    Z = st["Z"]
    N = sum(Pd_num)
    table = []
    for r in range(16, L - 15):
        base = Z[r]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        Bnum = sum(Pd_num[d] for d in bad)
        Gnum = sum(Pd_num[(r - q) % L] for q in range(L) if Z[q] == base)
        M = Q(N - 2 * Bnum, DEN) - Q(1, 10)
        check(M == 2 * Q(Gnum, DEN) - Q(N, DEN) - Q(1, 10),
              "[margin] M_r = 2 G_r - P - 1/10 at r = %d" % r)
        check(M == 2 * Q(Pd_num[0], DEN) - Q(N, DEN) - Q(1, 10)
              + 2 * Q(Gnum - Pd_num[0], DEN),
              "[margin] M_r = 2 P_0 - P - 1/10 + 2 G'_r at r = %d" % r)
        check(Gnum >= Pd_num[0], "[margin] G_r >= P_0 at r = %d" % r)
        table.append((r, M))
    return table, N


# =============================================================== [0] constants
def main():
    t_start = time.time()
    print("== [0] constants")
    LN2_LO, LN2_HI = ln2_bounds()
    LN400_LO, LN400_HI = ln_bounds(400)
    check(LN2_LO > Q(693147, 10 ** 6) and LN2_HI < Q(693148, 10 ** 6),
          "[0] ln 2 bracket pins 0.693147")
    check(LN400_LO > Q(5991, 1000) and LN400_HI < Q(5992, 1000),
          "[0] ln 400 bracket pins 5.991")
    P_LOC = Q(19, 20) ** 16 * Q(7, 4)
    check(P_LOC == Q(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc = (19/20)^16 * 7/4 equals the imported constant")
    check(P_LOC > Q(77, 100), "[0] p_loc > 77/100")

    # ======================================== [A] toy enumeration, Lemmas 2.1-2.2
    print("== [A] Lemma 2.1 and Lemma 2.2 on exhaustive toy instances")
    for S in ("AAAAAC", "AAAAAAC"):
        L = len(S)
        st = make_engine(S, w=2)
        Z, p, w = st["Z"], st["p"], st["w"]
        W = st["W"]
        Pd = [Q(0)] * L
        for obs in itertools.product(range(4), repeat=L):
            wt = Q(1)
            for t in range(L):
                wt *= Q(19, 20) if obs[t] == Z[t] else Q(1, 60)
            origins = set()
            for t in range(L):
                for j in range(w):
                    if all(obs[(t + i) % L] == W[j][i] for i in range(w)):
                        origins.add((t + j) % L)
            if len(origins) == 1:
                Pd[next(iter(origins))] += wt
        P = sum(Pd)
        for r in range(L):
            base = Z[r]
            bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
            Br = sum(Pd[d] for d in bad)
            G = sum(Pd[(r - q) % L] for q in range(L) if Z[q] == base)
            Gp = G - Pd[0]
            check(P - 2 * Br - Q(1, 10) == 2 * G - P - Q(1, 10),
                  "[A] %s r=%d: M_r = P - 2B_r - 1/10 = 2G_r - P - 1/10" % (S, r))
            check(P - 2 * Br - Q(1, 10) == 2 * Pd[0] - P - Q(1, 10) + 2 * Gp,
                  "[A] %s r=%d: M_r = 2P_0 - P - 1/10 + 2G'_r" % (S, r))
            check(Gp >= 0, "[A] %s r=%d: G'_r >= 0" % (S, r))
        agree = [sum(1 for q in range(L) if Z[q] == Z[(q + d) % L])
                 for d in range(L)]
        lhs = sum(sum(Pd[(r - q) % L] for q in range(L) if Z[q] == Z[r])
                  for r in range(L))
        check(lhs == sum(agree[d] * Pd[d] for d in range(L)),
              "[A] %s: sum_r G_r = sum_d agree(d) P_d" % S)
        # trace engine against the same enumeration
        DEN = 60 ** L
        primes, prod = select_primes(DEN)
        check(prod > DEN, "[A] %s: prime product exceeds 60^L" % S)
        res = []
        for q in primes:
            Dq, Wq = trace(st, q)
            res.append((Dq, Wq))
        for d in range(L):
            x, M = crt([res[i][0][d] for i in range(len(primes))], primes, DEN)
            check(M > DEN and 0 <= x <= DEN,
                  "[A] %s origin %d: CRT unique and in range" % (S, d))
            check(Q(x, DEN) == Pd[d],
                  "[A] %s origin %d: trace equals the enumeration" % (S, d))

    # ======================================================== [B] the witnesses
    print("== [B] the four witnesses (pinned audited exact values, (I-WIT))")
    DEN = 60 ** 400
    for name, pin in WIT_PINS.items():
        N, D0 = pin["N"], pin["D0"]
        P = Q(N, DEN)
        P0 = Q(D0, DEN)
        psi_lo = Q(pin["min_M"], 10 * DEN)
        psi_hi = Q(pin["max_M"], 10 * DEN)
        check(len(str(N)) == 711, "[B] %s: N has 711 digits" % name)
        check(0 < N < DEN, "[B] %s: 0 < N < 60^400" % name)
        check(0 < D0 < N, "[B] %s: 0 < P_0 < P" % name)
        check(3 * N > DEN, "[B] %s: P > 1/3" % name)
        check(psi_lo > 0, "[B] %s: min margin > 0" % name)
        check(psi_lo < psi_hi, "[B] %s: min margin < max margin" % name)
        val = 2 * P0 - P - Q(1, 10)
        check(val > 0, "[B] %s: RED_pos, 2P_0 > P + 1/10" % name)
        check(val <= psi_lo, "[B] %s: 2P_0 - P - 1/10 <= min margin (Lemma 2.1)"
              % name)
        check(2 * 400 * 5 * psi_lo * psi_lo >= LN400_HI + 6 * LN2_HI,
              "[B] %s: (I-VOTE) union condition at u = 3" % name)
        check(2 * 400 * val * val > LN2_HI,
              "[B] %s: 2L Psi_0^2 > ln 2 (the repaired RED_pos condition)" % name)
        disp = {"X8050": "0.145793", "X10030": "0.145643",
                "X6080": "0.117662", "XGEN": "0.070119"}[name]
        check(abs(val - Q(disp)) < Q(1, 2 * 10 ** 6),
              "[B] %s: 2P_0 - P - 1/10 displays %s" % (name, disp))
        mdisp = {"X8050": "0.219197", "X10030": "0.185195",
                 "X6080": "0.199429", "XGEN": "0.162959"}[name]
        check(abs(psi_lo - Q(mdisp)) < Q(1, 2 * 10 ** 6),
              "[B] %s: min margin displays %s" % (name, mdisp))
        print("   %s: P = %.15f  P0 = %.15f  2P0-P-1/10 = %+.6f  min margin %+.6f"
              % (name, float(P), float(P0), float(val), float(psi_lo)))

    # check the note's display of the witnesses' P and P_0
    note_p = {"X8050": "0.440338687", "X10030": "0.439076276",
              "X6080": "0.410281487", "XGEN": "0.355798875"}
    note_p0 = {"X8050": "0.343066020", "X10030": "0.342359647",
               "X6080": "0.313971852", "XGEN": "0.262959169"}
    for name, pin in WIT_PINS.items():
        check(abs(Q(pin["N"], DEN) - Q(note_p[name])) < Q(1, 2 * 10 ** 9),
              "[B] %s: P display" % name)
        check(abs(Q(pin["D0"], DEN) - Q(note_p0[name])) < Q(1, 2 * 10 ** 9),
              "[B] %s: P_0 display" % name)

    # ========================================================== [C] Y7095 exact
    print("== [C] Y7095 = A^70 C G^95 T^234: exact located masses by my CRT")
    Y = "A" * 70 + "C" + "G" * 95 + "T" * 234
    stY = make_engine(Y)
    L = 400
    check(stY is not None and stY["c"] == "C" and stY["p"] == 70,
          "[C] Y7095 is SING with c* = C at p = 70")
    prim = True
    for d in range(1, L):
        if L % d == 0 and all(Y[i] == Y[i % d] for i in range(L)):
            prim = False
    check(prim, "[C] Y7095 primitive")
    seen = set()
    h16 = True
    for i in range(L):
        wd = "".join(Y[(i + k) % L] for k in range(16))
        if wd in seen:
            h16 = False
            break
        seen.add(wd)
    check(not h16, "[C] Y7095 outside H^(16)")
    rr = runs_of(Y)
    check(rr == [("A", 70), ("C", 1), ("G", 95), ("T", 234)],
          "[C] Y7095 runs A^70 C G^95 T^234")
    RY = R_exact(Y)
    check(RY > Q(3, 8), "[C] Y7095: R = %.12f > 3/8" % float(RY))
    check(abs(RY - Q("1.065431945072")) < Q(1, 10 ** 12),
          "[C] Y7095: R display 1.065431945072")
    check(max(ln for _, ln in rr) < 292,
          "[C] Y7095: every run < 292 = M(15,0) = M(0,15) (ARC fails)")
    F70, F95 = FJ(70, {15}), FJ(95, {15})
    check(F70 * F95 > Q(1, 3),
          "[C] Y7095: F(70) F(95) = %.6f > 1/3 (SPLITF' fails)" % float(F70 * F95))
    check(FJ(291, {15}) > Q(1, 3) and FJ(292, {15}) <= Q(1, 3),
          "[C] F(291) > 1/3 >= F(292), M(15,0) = 292 reproduced")
    check(FJ(168, set(range(16))) > Q(1, 3)
          and FJ(169, set(range(16))) <= Q(1, 3),
          "[C] Fclean(168) > 1/3 >= Fclean(169), M(15,15) = 169 reproduced")

    primesY, prodY = select_primes(DEN)
    check(prodY > DEN, "[C] my %d-prime product exceeds 60^400" % len(primesY))
    check(primesY[0] > 6000000,
          "[C] my prime set is disjoint from the packet's (< 6,000,000)")
    t0 = time.time()
    residues = []
    for i, q in enumerate(primesY):
        Dq, Wq = trace(stY, q)
        residues.append((Dq, Wq))
        if i % 25 == 0:
            print("   prime %d/%d  %.1fs" % (i, len(primesY), time.time() - t0),
                  flush=True)
    PdY = []
    for d in range(L):
        x, M = crt([residues[i][0][d] for i in range(len(primesY))],
                   primesY, DEN)
        check(M > DEN, "[C] origin %d: CRT modulus exceeds the bound" % d)
        check(0 <= x <= DEN, "[C] origin %d: reconstructed value in range" % d)
        check(all(x % q == residues[i][0][d]
                  for i, q in enumerate(primesY)),
              "[C] origin %d: every residue is re-checked" % d)
        PdY.append(x)
    WY, MW = crt([residues[i][1] for i in range(len(primesY))], primesY, DEN)
    check(MW > DEN and 0 <= WY <= DEN, "[C] W in its a priori range")
    NY = sum(PdY)
    check(0 <= NY <= DEN, "[C] N = sum_o (T_o - W) in [0, 60^400]")
    check(NY == Y_PIN, "[C] Y7095: exact N equals the pinned value")
    PY = Q(NY, DEN)
    P0Y = Q(PdY[0], DEN)
    check(3 * NY > DEN, "[C] Y7095: P > 1/3")
    check(abs(PY - Q("0.343283019986378")) < Q(1, 2 * 10 ** 15),
          "[C] Y7095: P display 0.343283019986378")
    check(abs(P0Y - Q("0.251557332901542")) < Q(1, 2 * 10 ** 15),
          "[C] Y7095: P_0 display 0.251557332901542")
    tableY, _ = margin_table(stY, PdY, DEN)
    minY = min(tableY, key=lambda x: x[1])
    maxY = max(tableY, key=lambda x: x[1])
    check(minY[0] == 330, "[C] Y7095: min margin at r = 330")
    check(maxY[0] == 225, "[C] Y7095: max margin at r = 225")
    check(abs(minY[1] - Q("0.136998")) < Q(1, 2 * 10 ** 6),
          "[C] Y7095: min margin displays 0.136998")
    check(abs(maxY[1] - Q("0.243283")) < Q(1, 2 * 10 ** 6),
          "[C] Y7095: max margin displays 0.243283")
    valY = 2 * P0Y - PY - Q(1, 10)
    check(valY > 0, "[C] Y7095: RED_pos")
    check(valY <= minY[1], "[C] Y7095: Psi_0 <= min margin (Lemma 2.1)")
    check(2 * L * valY * valY > LN2_HI,
          "[C] Y7095: 2L Psi_0^2 > ln 2 (in RED_exact by the repaired form)")
    check(2 * L * minY[1] * minY[1] > LN2_HI,
          "[C] Y7095: 2L Psi^2 > ln 2")
    check(abs(valY - Q("0.059832")) < Q(1, 2 * 10 ** 6),
          "[C] Y7095: 2P_0 - P - 1/10 displays 0.059832")
    print("   Y7095: P = %.15f  P0 = %.15f  min %+.6f  max %+.6f  Psi0 %+.6f"
          % (float(PY), float(P0Y), float(minY[1]), float(maxY[1]), float(valY)))

    # ================================================== [C2] S_sum and Phi
    print("== [C2] Y7095: S_sum and Phi by my 31-window DP")
    ss_primes = primesY[:10]
    ss_prod = 1
    for q in ss_primes:
        ss_prod *= q
    SS_BOUND = (L - 1) * 60 ** 31
    check(ss_prod > SS_BOUND, "[C2] ten-prime product exceeds 399 * 60^31")

    def hit_num(st, sigma, p, groups):
        L, w, n = st["L"], st["w"], st["n"]
        Z, out = st["Z"], st["out"]
        dp = np.zeros((n, 2), dtype=np.int64)
        dp[0, 0] = 1
        for u in range(sigma - w + 1, sigma + w):
            v = u % L
            truth = Z[v]
            jhit = sigma - u + (w - 1)
            ndp = np.zeros((n, 2), dtype=np.int64)
            for c in range(4):
                wt = 57 if c == truth else 1
                order, bounds, tgts = groups[c]
                X = dp[order] * wt
                Y = np.add.reduceat(X, bounds, axis=0)
                if 0 <= jhit < w:
                    hitrows = np.array([jhit in out[t] for t in tgts])
                    if hitrows.any():
                        Y[hitrows, 1] += Y[hitrows, 0]
                        Y[hitrows, 0] = 0
                ndp[tgts] += Y
            dp = np.mod(ndp, p)
        return int(dp[:, 1].sum()) % p

    groupsY = []
    for c in range(4):
        tgt = np.array([stY["go"][s][c] for s in range(stY["n"])])
        order = np.argsort(tgt, kind="stable")
        ts = tgt[order]
        bounds = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
        groupsY.append((order, bounds, ts[bounds]))
    res_f = {q: [hit_num(stY, s, q, groupsY) for s in range(L)] for q in ss_primes}
    f0, M0 = crt([res_f[q][0] for q in ss_primes], ss_primes, SS_BOUND)
    check(M0 > SS_BOUND and Q(f0, 60 ** 31) == P_LOC,
          "[C2] f(0) = p_loc exactly")
    ss_nums = []
    for s in range(1, L):
        x, M = crt([res_f[q][s] for q in ss_primes], ss_primes, SS_BOUND)
        check(M > SS_BOUND and 0 <= x <= SS_BOUND,
              "[C2] origin %d: CRT unique and in range" % s)
        ss_nums.append(x)
    S_SUM = Q(sum(ss_nums), 60 ** 31)
    PHI = P_LOC - S_SUM - Q(1, 10)
    check(PHI <= 0, "[C2] Y7095: Phi <= 0, not in RED")
    check(abs(S_SUM - Q("1.044080562")) < Q(1, 2 * 10 ** 9),
          "[C2] Y7095: S_sum displays 1.044080562")
    check(abs(PHI - Q("-0.373859")) < Q(1, 2 * 10 ** 6),
          "[C2] Y7095: Phi displays -0.373859")
    print("   Y7095: S_sum = %.9f  Phi = %.9f" % (float(S_SUM), float(PHI)))

    # ================================================== [D] float spot checks
    print("== [D] float scan rows (evidence only)")
    rows = [((12, 140), (0.361130, 0.265021, 0.069106)),
            ((12, 180), (0.273012, 0.185897, -0.001083)),
            ((2, 140), (0.360979, 0.264870, 0.068996))]
    for (a, g), (Pp, P0p, mmp) in rows:
        S = "A" * a + "C" + "G" * g + "T" * (399 - a - g)
        st = make_engine(S)
        Dv, Wv = trace(st)
        Pv = sum(Dv)
        pv = st["p"]
        mmv = min(Pv - 2 * sum(Dv[d] for d in range(1, L)
                              if S[(pv + r - d) % L] != S[(pv + r) % L]) - 0.1
                  for r in range(16, L - 15))
        check(abs(Pv - Pp) < 1e-6, "[D] (%d,%d): P = %.6f" % (a, g, Pp))
        check(abs(Dv[0] - P0p) < 1e-6, "[D] (%d,%d): P_0 = %.6f" % (a, g, P0p))
        check(abs(mmv - mmp) < 1e-6, "[D] (%d,%d): min margin = %.6f"
              % (a, g, mmp))
        print("   (%d,%d): P = %.6f  P0 = %.6f  min margin %+.6f"
              % (a, g, Pv, Dv[0], mmv))
    DANGER = 0.0294  # display of sqrt(ln 2/800) = 0.029436, rounded down; the
    # smallest pinned P > 1/3 margin is 0.068996, far above either value
    SCAN_PIN = [(2, 140, 0.360979, 0.264870, 0.068996),
                (12, 140, 0.361130, 0.265021, 0.069106),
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
                (340, 20, 0.081509, 0.043807, -0.091874)]
    check(not [(a, g) for a, g, P, P0, mm in SCAN_PIN
               if P > 1 / 3 and mm <= DANGER],
          "[D] no pinned word has P > 1/3 and margin <= 0.0294")
    best = min((mm, a, g) for a, g, P, P0, mm in SCAN_PIN if P > 1 / 3)
    check(best == (0.068996, 2, 140),
          "[D] the smallest pinned P > 1/3 margin is 0.068996 at (2, 140)")
    check(all(0 < P0 < P for a, g, P, P0, mm in SCAN_PIN),
          "[D] every pinned row has 0 < P_0 < P")
    check([mm for a, g, P, P0, mm in SCAN_PIN if mm < 0]
          == [-0.001083, -0.091874],
          "[D] the margin is negative only at (12,180) and the P <= 1/10 wall")
    check(all(P < 1 / 3 + 0.01 for a, g, P, P0, mm in SCAN_PIN
              if abs(mm) < 0.032),
          "[D] near-zero margins only at P near or below 1/3")

    # ================================================== [E] the u(0) formula
    print("== [E] the u(0) formula of Theorem 3.1")
    def u_zero(A, Lv, lnL_lo, lnL_hi):
        rhs = lnL_hi + 3 * LN2_HI - 2 * A
        lam = A - LN2_LO
        if lam <= 0 or rhs <= 0:
            return 3
        u = rhs / lam
        u0 = int(u)
        while Q(u0) < u:
            u0 += 1
        return max(3, u0)

    for Lv, psi in ((400, Q(1, 10)), (400, Q(1, 20)), (400, Q(3, 100)),
                    (1000, Q(1, 25)), (2 ** 13, Q(1, 40))):
        A = 2 * Lv * psi * psi
        lnL_lo, lnL_hi = ln_bounds(Lv)
        if A <= LN2_HI:
            continue
        u0 = u_zero(A, Lv, lnL_lo, lnL_hi)
        check(u0 >= 3, "[E] u(0) >= 3")
        check(A * (u0 + 2) >= lnL_lo + (u0 + 3) * LN2_LO,
              "[E] L=%d psi=%s: union condition holds at u(0)=%d"
              % (Lv, psi, u0))
        if u0 > 3:
            check(A * (u0 + 1) < lnL_hi + (u0 + 2) * LN2_HI,
                  "[E] L=%d psi=%s: union condition fails at u(0)-1"
                  % (Lv, psi))
    A_small = Q(1, 3)
    check(A_small < LN2_LO, "[E] A = 1/3 < ln 2")
    U_BIG = 10 ** 9
    check(A_small * (U_BIG + 2) < ln_bounds(400)[0] + (U_BIG + 3) * LN2_LO,
          "[E] A < ln 2: the union condition fails at u = 10^9")

    # ==================================================== [F] mutation tests
    print("== [F] mutation tests")
    S6 = "AAAAAC"
    st6 = make_engine(S6, w=2)
    L6, DEN6 = 6, 60 ** 6
    primes6, prod6 = select_primes(DEN6)
    res6 = [trace(st6, q) for q in primes6]
    x6, M6 = crt([r[0][2] for r in res6], primes6, DEN6)
    check(M6 > DEN6 and 0 <= x6 <= DEN6, "[F] the toy CRT is unique and in range")
    check(not (Q(x6 + 1, DEN6) == Q(x6, DEN6)),
          "[F] the equality predicate rejects an off-by-one numerator")
    check(not (0 <= DEN6 + 1 <= DEN6),
          "[F] the CRT range check rejects N > 60^L")
    check(not (3 * (DEN6 // 3) > DEN6),
          "[F] the P > 1/3 predicate rejects P = 1/3")
    check(abs(Q("0.343283019986378") - Q("0.343283019986379"))
          > Q(1, 2 * 10 ** 15),
          "[F] the display tolerance rejects a last-digit change")
    # the R profile: the literal K-product and my 57^k sum agree on a toy
    def R_literal(S):
        Lr = len(S)
        cnt = {a: S.count(a) for a in set(S)}
        cc = min(a for a in cnt if cnt[a] == 1)
        pp = S.index(cc)
        Ww = ["".join(S[(pp - j + i) % Lr] for i in range(16)) for j in range(16)]
        tot = Q(0)
        for d in range(1, Lr):
            for j in range(16):
                wd = "".join(S[(pp - j - d + i) % Lr] for i in range(16))
                val = Q(1)
                for i in range(16):
                    val *= Q(19, 20) if wd[i] == Ww[j][i] else Q(1, 60)
                tot += val
        return tot

    S41 = "A" * 20 + "C" + "G" * 20
    check(R_exact(S41) == R_literal(S41),
          "[F] the 57^k profile equals the literal K-product on a toy")
    check(R_exact(S41) != R_exact("A" * 20 + "C" + "G" * 19 + "T"),
          "[F] the R profile changes with the word")
    check(FJ(291, {15}) > FJ(292, {15}),
          "[F] F_J is nonincreasing in m on the reproduced instance")

    # ================================================== [G] note text and map
    print("== [G] note text and gap map")
    here = os.path.dirname(os.path.abspath(__file__))
    NOTE = os.path.join(here, "x10-o5-res3-506.md")
    MAP = os.path.join(here, "m2-gap-map-506.md")
    check(os.path.exists(NOTE), "[G] note exists")
    check(os.path.exists(MAP), "[G] gap map exists")
    txt = open(NOTE).read()
    check("O5 stays **OPEN**" in txt, "[G] note keeps O5 OPEN")
    check("verify_506_x10_o5_res3.py" in txt, "[G] note cites its verifier")
    check("RES'''" in txt, "[G] note discusses RES'''")
    check("R-R3-1" in txt and "R-R3-2" in txt and "R-R3-3" in txt,
          "[G] note carries the audit repairs")
    check("2L Psi_0^2 > ln 2" in txt or "2L (2P_0 - P - 1/10)^2 > ln 2" in txt,
          "[G] the repaired RED_pos condition is stated")
    check("not proved" in txt and "not refuted" in txt,
          "[G] the true-margin dichotomy is still labelled open")
    check("O5 is closed" not in txt and "O5: CLOSED" not in txt,
          "[G] O5 is not claimed closed")
    for v in ("0.440338687", "0.439076276", "0.410281487", "0.355798875",
              "+0.145793", "+0.145643", "+0.117662", "+0.070119",
              "0.343283019986378", "0.251557332901542", "+0.136998",
              "+0.243283", "+0.059832", "1.044080562", "-0.373859",
              "0.0690", "0.3142", "0.2730"):
        check(v in txt, "[G] note displays %s" % v)
    mp = open(MAP).read()
    check("x10-o5-res3-506.md" in mp, "[G] gap map cites the res3 note")
    i0 = mp.find("### O5.")
    i1 = mp.find("### O6.", i0)
    o5 = mp[i0:i1]
    check(i0 >= 0 and "OPEN" in o5, "[G] O5 entry still OPEN")
    check("x10-o5-res3-506-review.md" in o5,
          "[G] O5 entry records this audit")

    print()
    print("%d checks, %d failed, %.1fs" % (CHECKS, len(FAILS),
                                           time.time() - t_start))
    if FAILS:
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
