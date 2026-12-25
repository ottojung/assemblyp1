#!/usr/bin/env python3
"""Independent audit checker for long-exact-repeat-proposer-506.md (XREP, Theorem XR; #506, epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_long_exact_repeat_proposer_audit.py [--mutate]

Written from the note's text, without the note's verifier's code.  The only
inputs shared with that verifier are the seeded constructions of the explicit
words (O1, X1-X4, N2, IL, RUN and the scaled R3X analogs), whose details the
note leaves out (finding R-XR-5 of the review); they are re-implemented here
from the review's replacement text.  Prints "OK: N checks passed" and exits 0
when every check passes.  With --mutate one false claim is injected in every
block; every block must then fail, the script prints "MUTATION: b/b blocks
caught" and exits 1 (exit 2 if some block missed its mutation).  It never
prints OK under --mutate.

Blocks
  [A] Lemma S for arbitrary column sets, in particular a k-mer plus one far
      column (the edge certificates), by full noise enumeration.
  [B] Lemma W, Theorem B (BEST) and Corollary B1 (own compaction, own Bareiss
      determinant) against brute-force own-length fibres: binary h <= 12,
      ternary h <= 7, quaternary h <= 5, every 2 <= L <= h.
  [C] Theorem CH with an own maximal-repeat implementation (binary h <= 13,
      ternary h <= 8); the C_506 words without a count-1 window; Corollary NR
      in the note's form and in the general form P X Q U P Y Q V.
  [D] Lemma XR1 (1)-(3) and Lemma XR2 by brute force; Proposition RUN by brute
      force for periods 1-3 and every cap k with 2p + k <= L - 1.
  [E] Lemma UNIT: every C_506 member has gcd of its L-mer counts 1 (binary
      h <= 12, ternary h <= 8, quaternary h <= 6); every primitive word with
      gcd g > 1 has a non-primitive g-th power in its own-length fibre (the
      repaired proof, including h/g < L); the ratio reconstruction of all
      counts from frequencies with relative error delta < 1/(4M(M-1)+1).
  [F] decision margins: count(z) = min(c, M+1) at the extreme errors, the
      count test, the union-bound sizes, 7.6252 > 11 ln 2, the vote tails; the
      margins of the unit-free variant (eps' = 1/(50H)).
  [G] constants: exact Need on every (L, j) with H < 12800 (max 1.00239e10 at
      (404, 1)); an own majorant on 42 <= k <= 400 and an own tail bound; the
      same for the unit-free variant (c' = 4e10); the table of §5.
  [H] explicit words at L = 1000: O1, X1-X4 (class facts, own compacted BEST,
      branch vertices, unitig multiplicities, vertex counts), N2 and IL (not
      in C_506), RUN (in C_506, (KRmu) fails), O2, ababbabb.
  [I] own exact-oracle XREP and unit-free variant: one fixed estimate per
      (sample, pattern), z** equal to the relay estimate of v, adversarial and
      random errors inside the tolerances; small members of every shape, the
      L = 1000 members, non-members within the loop bounds.
  [J] Proposition R3X: the full 23068672-letter word (separators, block
      multiplicities, every window near the two runs) and scaled analogs by
      brute force.
  [K] repository facts: Lemma 2 of the tournament note, the own-length
      definition of C_506, LMARK merged with family 43, TWIN retired.
"""
import itertools
import math
import os
import random
import sys
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []
INFO = {}


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LET = "ACGT"
KEEP = Fr(19, 20)
SUB = Fr(1, 60)
RHO = Fr(3307, 3136)
R59 = Fr(59, 56)
QQ = Fr(20, 19)
LNB = Fr(6932, 10000)
MCAP = 4


def cdiv(a, b):
    return -(-a // b)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


# --------------------------------------------------------------------------- word tools (own)
def cyc(S, x, j):
    h = len(S)
    x %= h
    out = []
    while j > 0:
        t = min(j, h - x)
        out.append(S[x:x + t])
        j -= t
        x = 0
    return "".join(out)


def windows(S, j):
    return [cyc(S, x, j) for x in range(len(S))]


def cnt(S, j):
    return Counter(windows(S, j))


def is_prim(S):
    return (S + S).find(S, 1) == len(S)


def canon(S):
    return min(S[i:] + S[:i] for i in range(len(S)))


def canon_fast(S):
    """least rotation, Booth."""
    s = S + S
    n = len(S)
    f = [-1] * (2 * n)
    k = 0
    for j in range(1, 2 * n):
        sj = s[j]
        i = f[j - k - 1]
        while i != -1 and sj != s[k + i + 1]:
            if sj < s[k + i + 1]:
                k = j - i - 1
            i = f[i]
        if sj != s[k + i + 1]:
            if sj < s[k]:
                k = j
            f[j - k] = -1
        else:
            f[j - k] = i + 1
    return s[k:k + n]


def klog(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def kS(h, L):
    return min(klog(h), L // 2)


def bareiss(A):
    """integer determinant (fraction-free elimination)."""
    n = len(A)
    if n == 0:
        return 1
    A = [row[:] for row in A]
    sign = 1
    prev = 1
    for i in range(n - 1):
        if A[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if A[r][i] != 0), None)
            if sw is None:
                return 0
            A[i], A[sw] = A[sw], A[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * A[i][i] - A[r][i] * A[i][c]) // prev
            A[r][i] = 0
        prev = A[i][i]
    return sign * A[n - 1][n - 1]


def best_test(arrows):
    """arrows: dict (tail, head) -> multiplicity over a strongly connected multigraph (parallel distinguished).
    Returns (t * prod (deg-1)!, prod m!)."""
    nodes = sorted(set(a for a, _ in arrows) | set(b for _, b in arrows))
    ix = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    lap = [[0] * n for _ in range(n)]
    dout = [0] * n
    for (a, b), m in arrows.items():
        i, j = ix[a], ix[b]
        dout[i] += m
        if i != j:
            lap[i][i] += m
            lap[i][j] -= m
    t = bareiss([row[1:] for row in lap[1:]])
    ec = t
    for d in dout:
        ec *= math.factorial(d - 1)
    pm = 1
    for m in arrows.values():
        pm *= math.factorial(m)
    return ec, pm


def full_graph(S, L):
    E = cnt(S, L)
    return {(e[:-1], e[1:]): m for e, m in E.items()}, E


def compact_graph(S, L):
    """own compaction: branch vertices and unitigs (as arrows between branch vertices, with ids)."""
    E = cnt(S, L)
    outs = defaultdict(list)
    ins = defaultdict(list)
    for e in E:
        outs[e[:-1]].append(e)
        ins[e[1:]].append(e)
    verts = set(outs) | set(ins)
    br = set(v for v in verts if len(outs[v]) != 1 or len(ins[v]) != 1)
    units = []
    for v in br:
        for e in outs[v]:
            m = E[e]
            w = e[1:]
            const = True
            while w not in br:
                e2 = outs[w][0]
                if E[e2] != m:
                    const = False
                w = e2[1:]
            units.append((v, w, m, e, const))
    return br, units, E


def member_bf_groups(words, L):
    """map spectrum key -> list of rotation classes (words are least rotations)."""
    g = defaultdict(list)
    key = {}
    for w in words:
        k = tuple(sorted(windows(w, L)))
        key[w] = k
        g[k].append(w)
    return g, key


def in_C506_best(S, L):
    """own C_506 test via the compacted BEST count (Corollary B1)."""
    if not is_prim(S):
        return False
    br, units, E = compact_graph(S, L)
    if not br:
        return True
    arrows = defaultdict(int)
    # unitigs are distinct arrows of G^; parallel unitigs between the same ends are distinct objects
    nodes = sorted(br)
    ix = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    lap = [[0] * n for _ in range(n)]
    dout = [0] * n
    pm = 1
    for (a, b, m, _, _) in units:
        i, j = ix[a], ix[b]
        dout[i] += m
        if i != j:
            lap[i][i] += m
            lap[i][j] -= m
        pm *= math.factorial(m)
    ec = bareiss([row[1:] for row in lap[1:]])
    for d in dout:
        ec *= math.factorial(d - 1)
    return ec == pm


def class_facts(S, L, k):
    """(KRmu) at cap k (via Lemma XR1(3): min k-mer count inside F equals c(F)), max count, (U), (W1)."""
    h = len(S)
    cF = cnt(S, L - 1)
    ck = cnt(S, k)
    fw = [cF[w] for w in windows(S, L - 1)]
    kw = [ck[w] for w in windows(S, k)]
    w = L - k                      # k-mers inside an (L-1)-window: offsets 0..L-1-k
    ext = kw + kw[:w]
    dq = deque()
    viol = None
    for i in range(h + w - 1):
        while dq and ext[dq[-1]] >= ext[i]:
            dq.pop()
        dq.append(i)
        if dq[0] <= i - w:
            dq.popleft()
        if i >= w - 1:
            x = i - w + 1
            if ext[dq[0]] != fw[x] and viol is None:
                viol = x
    return dict(krmu=viol is None, viol=viol, maxc=max(fw), U=min(fw) == 1, w1=max(fw) == 1,
                nverts=len(cF))


def member_xr(S, L, k, M=MCAP):
    f = class_facts(S, L, k)
    return f["krmu"] and f["U"] and f["maxc"] <= M and in_C506_best(S, L)


def reps(alpha, h):
    return sorted(set(canon("".join(p)) for p in itertools.product(alpha, repeat=h)))


# --------------------------------------------------------------------------- block A
def block_A():
    B = "A"
    a11, a12, a21, a22 = KEEP, 3 * SUB, SUB, KEEP + 2 * SUB
    det = a11 * a22 - a12 * a21
    al, be = a22 / det, -a21 / det
    ok(B, al == R59 and be == Fr(-1, 56), "inverse channel 59/56, -1/56")

    def Kp(y, a):
        return KEEP if y == a else SUB

    def Mi(w, y):
        return al if w == y else be
    first = {(a, w): sum(Kp(y, a) * Mi(w, y) for y in LET) for a in LET for w in LET}
    second = {(a, w): sum(Kp(y, a) * Mi(w, y) ** 2 for y in LET) for a in LET for w in LET}
    ok(B, all(first[(a, w)] == (1 if a == w else 0) for a in LET for w in LET), "K M = I")
    ok(B, all(second[(a, a)] == RHO for a in LET) and all(second[(a, w)] == Fr(59, 3136) for a in LET for w in LET if a != w),
       "second moments")
    rng = random.Random(4242)
    n = 0
    for _ in range(80):
        h = rng.randint(4, 9)
        L = rng.randint(3, 6)
        S = "".join(rng.choice(LET) for _ in range(h))
        k = rng.randint(1, L - 1)
        x0 = rng.randrange(h)
        kap = cyc(S, x0, k) if rng.random() < 0.7 else "".join(rng.choice(LET) for _ in range(k))
        cols = list(range(k))
        lets = list(kap)
        if rng.random() < 0.8:                  # one far column, as in an edge certificate
            o = rng.randint(k, L - 1)
            cols.append(o)
            lets.append(rng.choice(LET))
        EX = Fr(0)
        EX2 = Fr(0)
        worst = Fr(0)
        for s in range(h):
            e1 = Fr(1)
            e2 = Fr(1)
            for c, wl in zip(cols, lets):
                a = S[(s + c) % h]
                e1 *= first[(a, wl)]
                e2 *= second[(a, wl)]
            EX += e1 / h
            EX2 += e2 / h
            worst = max(worst, e2)
        occ = sum(1 for s in range(h) if all(S[(s + c) % h] == wl for c, wl in zip(cols, lets)))
        target = Fr(occ, h) + (Fr(1, h) if MUT and n == 0 else 0)
        ok(B, EX == target, "E X_P = c(P)/h")
        ok(B, worst <= RHO ** len(cols) and EX2 <= RHO ** len(cols), "E[X^2] <= rho^|P|")
        ok(B, R59 ** len(cols) >= max(abs(al) ** (len(cols) - m) * abs(be) ** m for m in range(len(cols) + 1)), "|X| <= R^|P|")
        n += 1
    INFO["A"] = n


# --------------------------------------------------------------------------- block B
def lemma_w_word(walk):
    return "".join(e[0] for e in walk)


def block_B():
    B = "B"
    tot = bad_best = bad_comp = bad_w = 0
    for alpha, hmax in (("ab", 12), ("abc", 7), ("abcd", 5)):
        for h in range(2, hmax + 1):
            R = reps(alpha, h)
            for L in range(2, h + 1):
                groups, key = member_bf_groups(R, L)
                for w in R:
                    fib = groups[key[w]]
                    truth = is_prim(w) and len(fib) == 1
                    arrows, E = full_graph(w, L)
                    ec, pm = best_test(arrows)
                    pred = is_prim(w) and ec == pm
                    if MUT and h == 6 and L == 3:
                        pred = is_prim(w) and ec == pm * 2
                    tot += 1
                    bad_best += truth != pred
                    bad_comp += truth != in_C506_best(w, L)
                    # orbit identity: ec = prod m! * sum_T 1/sigma(T)
                    if h <= 8:
                        ssum = Fr(0)
                        for t in fib:
                            per = next(p for p in range(1, h + 1) if h % p == 0 and t[p:] + t[:p] == t)
                            ssum += Fr(per, h)
                        if ec != pm * ssum:
                            bad_best += 1
                    # Lemma W: the window sequence of w is a closed walk whose first letters spell w
                    ws = windows(w, L)
                    if lemma_w_word(ws) != w or any(ws[i][1:] != ws[(i + 1) % h][:-1] for i in range(h)):
                        bad_w += 1
    ok(B, bad_best == 0, "Theorem B and the orbit identity agree with brute force (%d mismatches)" % bad_best)
    ok(B, bad_comp == 0, "Corollary B1 (own compaction) agrees with brute force (%d)" % bad_comp)
    ok(B, bad_w == 0, "Lemma W")
    INFO["B"] = tot


# --------------------------------------------------------------------------- block C: chord criterion
def maximal_repeats(S, L):
    """None if some (L-1)-window occurs 3+ times; else list of repeats, each a set of positions (both copies)."""
    h = len(S)
    fw = windows(S, L - 1)
    pos = defaultdict(list)
    for x, v in enumerate(fw):
        pos[v].append(x)
    if max(len(p) for p in pos.values()) > 2:
        return None
    partner = {}
    for p in pos.values():
        if len(p) == 2:
            partner[p[0]], partner[p[1]] = p[1], p[0]
    Lw = windows(S, L)
    # union-find over count-2 positions: x ~ partner(x); x ~ x+1 when x is parallel (W_x = W_x')
    par = {x: x for x in partner}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    def uni(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            par[ra] = rb
    for x in partner:
        uni(x, partner[x])
        if Lw[x] == Lw[partner[x]]:
            y = (x + 1) % h
            if y in partner:
                uni(x, y)
    cls = defaultdict(set)
    for x in partner:
        cls[find(x)].add(x)
    return list(cls.values())


def arcs_of(posset, h):
    """split a set of circle positions into maximal arcs of consecutive positions."""
    ps = sorted(posset)
    if len(ps) == h:
        return [ps]
    arcs = []
    start = None
    for x in ps:
        if (x - 1) % h not in posset:
            start = x
            a = [x]
            y = (x + 1) % h
            while y in posset:
                a.append(y)
                y = (y + 1) % h
            arcs.append(a)
    return arcs


def repeat_shape(S, L, cls):
    """a maximal repeat is an arc A = {a, ..., a + r} and its partner arc A + d, disjoint from A."""
    h = len(S)
    fw = windows(S, L - 1)
    where = defaultdict(list)
    for x, v in enumerate(fw):
        where[v].append(x)
    part = {x: [y for y in where[fw[x]] if y != x][0] for x in cls}
    if len(cls) % 2:
        return False
    r1 = len(cls) // 2
    for a in cls:
        d = (part[a] - a) % h
        A = [(a + i) % h for i in range(r1)]
        if all(x in cls and part[x] == (x + d) % h for x in A):
            Ap = set((x + d) % h for x in A)
            if Ap | set(A) == cls and not (Ap & set(A)):
                return True
    return False


def interleave_any(reps_, h):
    lab = {}
    arcs = []
    for i, r in enumerate(reps_):
        for a in arcs_of(r, h):
            arcs.append((a[0], i))
    arcs.sort()
    seq = [i for _, i in arcs]
    occ = defaultdict(list)
    for t, i in enumerate(seq):
        occ[i].append(t)
    ids = list(occ)
    for a in ids:
        for b in ids:
            if a < b and len(occ[a]) == 2 and len(occ[b]) == 2:
                a1, a2 = occ[a]
                b1, b2 = occ[b]
                if a1 < b1 < a2 < b2 or b1 < a1 < b2 < a2:
                    return True
    return False


def euler_fibre(S, L):
    """every rotation class with the L-spectrum of S, by enumerating label words of Euler circuits."""
    E = cnt(S, L)
    h = len(S)
    rem = dict(E)
    start = S[:L - 1]
    seq = []
    res = set()
    key = sorted(windows(S, L))

    def dfs(cur, n):
        if n == h:
            W = "".join(seq)
            if sorted(windows(W, L)) == key:
                res.add(canon(W))
            return
        for b in LET:
            e = cur + b
            if rem.get(e, 0) > 0:
                rem[e] -= 1
                seq.append(cur[0])
                dfs(e[1:], n + 1)
                seq.pop()
                rem[e] += 1
    dfs(start, 0)
    return res


def block_C():
    B = "C"
    tot = bad = 0
    shape_bad = 0
    nou = 0
    for alpha, hmax in (("ab", 13), ("abc", 8)):
        for h in range(2, hmax + 1):
            R = reps(alpha, h)
            for L in range(2, h + 1):
                groups, key = member_bf_groups(R, L)
                for w in R:
                    if not is_prim(w):
                        continue
                    single = len(groups[key[w]]) == 1
                    if single and h > L and min(cnt(w, L - 1)[v] for v in windows(w, L - 1)) >= 2:
                        nou += 1
                    mr = maximal_repeats(w, L)
                    if mr is None:
                        continue
                    for r in mr:                     # each maximal repeat: an arc A and its shift A + d
                        if not repeat_shape(w, L, r):
                            shape_bad += 1
                    pred = not interleave_any(mr, h)
                    if MUT and h == 9:
                        pred = True
                    tot += 1
                    bad += pred != single
    ok(B, bad == 0, "Theorem CH by brute force (%d mismatches of %d)" % (bad, tot))
    ok(B, shape_bad == 0, "maximal repeats are pairs of disjoint equal arcs (%d bad)" % shape_bad)
    ok(B, nou == 417, "C_506 words with h > L and no count-1 window: %d" % nou)
    # Corollary NR (note's form) and the general form P X Q U P Y Q V
    rng = random.Random(661)
    nr = gen = 0
    for trial in range(160):
        L = rng.randint(3, 8)
        P = "".join(rng.choice(LET) for _ in range(rng.randint(L - 1, L + 2)))
        Q = "".join(rng.choice(LET) for _ in range(rng.randint(L - 1, L + 2)))
        U = "".join(rng.choice(LET) for _ in range(rng.randint(1, 2 * L)))
        V = "".join(rng.choice(LET) for _ in range(rng.randint(1, 2 * L)))
        if trial % 2 == 0:
            X = rng.choice(LET)
            Y = rng.choice([c for c in LET if c != X])
        else:                                   # general middles, possibly of different lengths
            X = "".join(rng.choice(LET) for _ in range(rng.randint(1, L)))
            Y = "".join(rng.choice(LET) for _ in range(rng.randint(1, L)))
            if X == Y:
                continue
        if U == V:
            continue
        S = P + X + Q + U + P + Y + Q + V
        T = P + Y + Q + U + P + X + Q + V
        ok(B, sorted(windows(S, L)) == sorted(windows(T, L)), "NR: same L-spectrum")
        if is_prim(S) and max(cnt(S, L - 1).values()) <= 2:
            ok(B, canon_fast(S) != canon_fast(T) and not in_C506_best(S, L), "NR: not a rotation, not in C_506")
            if trial % 2 == 0:
                nr += 1
            else:
                gen += 1
    # with U = V the corollary fails: S = P x Q U P x' Q U can be in C_506 (one maximal repeat Q U P)
    cex = []
    for (L, P, x, Q, U, y) in ((4, "GTGC", "G", "TCAG", "", "C"), (4, "GTAG", "C", "ATAC", "G", "G"),
                               (5, "TGCT", "A", "ACTC", "", "C")):
        S = P + x + Q + U + P + y + Q + U
        fib = euler_fibre(S, L)
        cex.append((S, L, len(fib)))
        good = is_prim(S) and max(cnt(S, L - 1).values()) <= 2 and len(fib) == 1 and in_C506_best(S, L)
        mr = maximal_repeats(S, L)
        ok(B, good and len(mr) == 1, "U = V: the hypothesis U != V of the repaired Corollary NR is needed: %s" % S)
    rng = random.Random(662)
    nuv = 0
    for _ in range(400):
        L = rng.randint(3, 6)
        P = "".join(rng.choice(LET) for _ in range(rng.randint(L - 1, L + 1)))
        Q = "".join(rng.choice(LET) for _ in range(rng.randint(L - 1, L + 1)))
        U = "".join(rng.choice(LET) for _ in range(rng.randint(0, 3)))
        x = rng.choice(LET)
        y = rng.choice([c for c in LET if c != x])
        S = P + x + Q + U + P + y + Q + U
        if is_prim(S) and max(cnt(S, L - 1).values()) <= 2 and in_C506_best(S, L):
            nuv += 1
    ok(B, nuv > 0, "U = V members are common (%d of 400)" % nuv)
    INFO["C"] = (tot, nou, nr, gen, cex, nuv)


# --------------------------------------------------------------------------- block D: Lemma XR1, XR2, RUN
def occurrences(S, P):
    h = len(S)
    return [x for x in range(h) if cyc(S, x, len(P)) == P]


def kr_lmark(S, L, k):
    """LMARK's (KR), explicit-offset form."""
    h = len(S)
    C = {j: cnt(S, j) for j in range(1, k + 1)}
    for x in range(h):
        good = False
        for t in range(1, L):
            for j in range(1, k + 1):
                if t + j > L:
                    break
                if C[j][cyc(S, x + t, j)] == 1:
                    good = True
                    break
            if good:
                break
        if not good:
            return False
    return True


def block_D():
    B = "D"
    n1 = n3 = nxr2 = 0
    bad = 0
    for alpha, hmax in (("ab", 10), ("abc", 6)):
        for h in range(3, hmax + 1):
            for w in reps(alpha, h):
                for L in range(3, h + 1):
                    cF = cnt(w, L - 1)
                    cL = cnt(w, L)
                    for k in range(1, L):
                        ck = cnt(w, k)
                        for x in range(h):
                            F = cyc(w, x, L - 1)
                            mins = min(ck[F[s:s + k]] for s in range(L - k))
                            # every k-mer inside F has count >= c(F)
                            if mins < cF[F]:
                                bad += 1
                            for s in range(L - k):
                                kap = F[s:s + k]
                                if ck[kap] == cF[F]:
                                    # XR1(1): every occurrence of kap is at offset s inside an occurrence of F
                                    oF = set(occurrences(w, F))
                                    if any((y - s) % h not in oF for y in occurrences(w, kap)):
                                        bad += 1
                                    # XR1(2): far column L-1-s counts the arrows F b
                                    for b in alpha:
                                        lhs = sum(1 for y in occurrences(w, kap) if w[(y + L - 1 - s) % h] == b)
                                        if lhs != cL[F + b]:
                                            bad += 1
                                    n1 += 1
                                    break
                        # XR1(3): (KRmu) at cap k (via min) vs the definition by any certificate of length <= k
                        f = class_facts(w, L, k)
                        Cj = {j: cnt(w, j) for j in range(1, k + 1)}
                        defn = all(any(Cj[j][cyc(w, x, L - 1)[s:s + j]] == cF[cyc(w, x, L - 1)]
                                       for j in range(1, k + 1) for s in range(L - j)) for x in range(h))
                        if f["krmu"] != defn:
                            bad += 1
                        n3 += 1
                        # XR2: (KR) => (KRmu), counts 1, C_506
                        if alpha == "ab" and h <= 10 and L < h and kr_lmark(w, L, k):
                            nxr2 += 1
                            if not (f["krmu"] and f["w1"] and f["U"] and in_C506_best(w, L)):
                                bad += 1
    if MUT:
        bad += 1
    ok(B, bad == 0, "Lemma XR1 (1)-(3), Lemma XR2 by brute force (%d failures)" % bad)
    # Proposition RUN, every cap k with 2p + k <= L - 1, periods 1..3
    nrun = 0
    badr = 0
    for h in range(6, 13):
        for w in reps("ab", h):
            if not is_prim(w):
                continue
            for p in (1, 2, 3):
                stretches = []
                for a in range(h):
                    if w[(a - 1) % h] == w[(a - 1 + p) % h]:
                        continue
                    l = p
                    while l < h and w[(a + l) % h] == w[(a + l - p) % h]:
                        l += 1
                    stretches.append((a, l))
                for L in range(3, h):
                    for k in range(1, L):
                        if 2 * p + k > L - 1:
                            continue
                        for (a, l) in stretches:
                            if L - 1 <= l < h:
                                nrun += 1
                                F = cyc(w, a, L - 1)
                                cF = cnt(w, L - 1)[F]
                                certified = any(cnt(w, j)[F[s:s + j]] == cF for j in range(1, k + 1) for s in range(L - j))
                                if certified:
                                    badr += 1
    ok(B, badr == 0 and nrun > 4955, "Proposition RUN by brute force (%d cases, %d failures)" % (nrun, badr))
    INFO["D"] = (n1, n3, nxr2, nrun)


# --------------------------------------------------------------------------- block E: Lemma UNIT
def farey(M):
    return sorted(set(Fr(a, b) for b in range(1, M + 1) for a in range(1, b + 1)))


def reconstruct(xhat, M):
    """counts from frequency estimates: ratios to the largest, rounded to the nearest a/b (b <= M), primitive vector."""
    e0 = max(xhat, key=lambda e: xhat[e])
    fs = farey(M)
    rat = {}
    for e, v in xhat.items():
        r = v / xhat[e0]
        rat[e] = min(fs, key=lambda f: (abs(f - r), f))
    den = 1
    for f in rat.values():
        den = den * f.denominator // math.gcd(den, f.denominator)
    vec = {e: int(f * den) for e, f in rat.items()}
    g = 0
    for v in vec.values():
        g = math.gcd(g, v)
    return {e: v // g for e, v in vec.items()}


def block_E():
    B = "E"
    nmem = nbadgcd = ngcd = npow = nsmall = 0
    recon_runs = recon_bad = 0
    for alpha, hmax in (("ab", 12), ("abc", 8), ("abcd", 6)):
        for h in range(2, hmax + 1):
            R = reps(alpha, h)
            for L in range(2, h + 1):
                groups, key = member_bf_groups(R, L)
                for w in R:
                    if not is_prim(w):
                        continue
                    E = cnt(w, L)
                    g = 0
                    for m in E.values():
                        g = math.gcd(g, m)
                    single = len(groups[key[w]]) == 1
                    if single:
                        nmem += 1
                        if g != 1:
                            nbadgcd += 1
                        # ratio reconstruction from frequencies with every error at the worst end
                        if max(E.values()) <= MCAP and len(E) <= 12:
                            H = 2 * h
                            M = MCAP
                            eps = Fr(1, (4 * M * (M - 1) + 2) * H)
                            keys = sorted(E)
                            for pat in range(4):
                                xh = {}
                                for i, e in enumerate(keys):
                                    s = 1 if ((i >> (pat & 1)) + pat) % 2 else -1
                                    xh[e] = Fr(E[e], h) + s * eps
                                rc = reconstruct(xh, M)
                                recon_runs += 1
                                recon_bad += rc != dict(E)
                    elif g > 1:
                        ngcd += 1
                        if h // g < L:
                            nsmall += 1
                        # the repaired proof: a non-primitive word (a g-th power) lies in the own-length fibre
                        if any(not is_prim(t) for t in groups[key[w]]):
                            npow += 1
    if MUT:
        nbadgcd += 1
    ok(B, nbadgcd == 0, "Lemma UNIT: every C_506 member has gcd 1 (%d members, %d bad)" % (nmem, nbadgcd))
    ok(B, ngcd > 0 and npow == ngcd, "gcd > 1: a g-th power in the own-length fibre (%d of %d)" % (npow, ngcd))
    ok(B, nsmall == 0, "h/g < L never occurs for a primitive word (%d)" % nsmall)
    ok(B, recon_bad == 0 and recon_runs > 1000, "ratio reconstruction exact at the worst errors (%d runs)" % recon_runs)
    # the margin: relative error delta < 1/(4M(M-1)+1) keeps ratio errors below half the Farey gap
    for M in range(2, 9):
        fs = [Fr(0)] + farey(M)
        gap = min(b - a for a, b in zip(fs, fs[1:]))
        delta = Fr(1, 4 * M * (M - 1) + 2)
        ok(B, gap == Fr(1, M * (M - 1)) and 2 * delta / (1 - delta) < gap / 2, "Farey margin at M=%d" % M)
    # C_506 compares only words of the note's own length: S' of length h/g is never in the fibre,
    # its g-th power is (example: a primitive word with all L-mer counts even)
    found = None
    for h in range(4, 13):
        for t_ in reps("ab", h):
            if is_prim(t_) and all(m % 2 == 0 for m in cnt(t_, 3).values()):
                found = t_
                break
        if found:
            break
    ok(B, found is not None, "a primitive word with all 3-mer counts even exists")
    INFO["E"] = (nmem, ngcd, npow, nsmall, recon_runs, found)


# --------------------------------------------------------------------------- parameters (from the note's §3 text)
_rp = {}


def rpow(b, k):
    if (b, k) not in _rp:
        _rp[(b, k)] = b ** k
    return _rp[(b, k)]


def bsize(r, e, X):
    return ceil_fr((2 * rpow(RHO, r) + 2 * (rpow(R59, r) + 1) * e / 3) / (e * e) * LNB * int(X).bit_length())


_par = {}


def par(L, H, epsden=12):
    key = (L, H, epsden)
    if key in _par:
        return _par[key]
    k = min(klog(H), L // 2)
    Nc = ceil_fr(Fr(76252, 10000) * H * rpow(QQ, k))
    eT = Fr(1, 8 * H)
    e = Fr(1, epsden * H)
    mT = bsize(k, eT, 4096 * Nc)
    mR = bsize(k, e, 4096 * H)
    mE = bsize(k + 1, e, 16384 * H * L)
    N = Nc + mT + mR + mE
    W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + H + 1) * k * mR
         + (k + L + H * (k + 1)) * mE + 8 * (k + 2) ** 2 * (L + H + 1) + 16 * H * L + 2 * H * H)
    if epsden == 50:            # repaired note: XREP' rounding term 16 M (k+2)^2 (4H + 1) of W'_blk
        W += 16 * MCAP * (k + 2) ** 2 * (4 * H + 1)
    d = dict(k=k, Nc=Nc, mT=mT, mR=mR, mE=mE, N=N, W=W)
    _par[key] = d
    return d


def need(L, j, epsden=12):
    H = L << j
    p = par(L, H, epsden)
    hmin = L + 1 if j == 1 else (L << (j - 1)) + 1
    return Fr(2, 3) * 52500 * max(p["W"], p["N"] * L) / Fr(hmin) ** 4, p


# --------------------------------------------------------------------------- block F: margins
def block_F():
    B = "F"
    M = MCAP
    okc = True
    for H in (40, 400, 1600, 6400, 12800):
        eps = Fr(1, (2 * M + 4) * H)
        if MUT and H == 400:
            eps = Fr(1, (2 * M + 3) * H) * Fr(11, 10)
        for h in range(2, H + 1):
            for zs in (Fr(1, h) - eps, Fr(1, h) + eps):
                for c in range(0, M + 4):
                    for z in (Fr(c, h) - eps, Fr(c, h) + eps):
                        got = sum(1 for i in range(1, M + 2) if z > (i - Fr(1, 2)) * zs)
                        if got != min(c, M + 1):
                            okc = False
    ok(B, okc, "count(z) = min(c, M+1) at the extreme errors")
    okt = True
    for H in (40, 800, 12800):
        eT = Fr(1, 8 * H)
        for h in range(2, H + 1):
            t = Fr(1, h)
            okt &= eT < 2 * eT < t - eT and 2 * t - eT > t + 3 * eT and t - eT > 2 * eT
    ok(B, okt, "count-test margins (count 0 vs >= 1; count 1 forced)")
    ok(B, 7.6252 > 11 * math.log(2) and math.exp(-7.6252) < 2 ** -11, "7.6252 > 11 ln 2")
    # union-bound sizes: (G_T) 2 N_c/(4096 N_c); (G_R) 2 h/(4096 H); (G_E) 2 * 4 h L/(16384 H L)
    ok(B, Fr(2, 4096) == Fr(1, 2048) and Fr(2 * 1, 4096) <= Fr(1, 2048) and Fr(2 * 4, 16384) <= Fr(1, 2048),
       "each event at most 2^-11")
    okv = True
    for u in range(3, 81):
        g = cdiv(u, 2)
        p = Fr(1, 512)
        tail = sum(math.comb(g, i) * p ** i * (1 - p) ** (g - i) for i in range(g + 1) if 2 * i >= g)
        okv &= tail <= Fr(1, 2 ** u) and 3 * g <= 2 * u
    ok(B, okv, "vote tails <= 2^-u and g <= 2u/3 for 3 <= u <= 80")
    # unit-free variant: eps' = 1/(50H) (M = 4): selection of a min-count k-mer, arrows, minimiser window, ratios
    okn = True
    for H in (40, 800, 12800):
        e = Fr(1, 50 * H)
        eT = Fr(1, 8 * H)
        for h in range(2, H + 1):
            t = Fr(1, h)
            for c in range(1, M + 1):
                okn &= (c + 1) * t - eT > c * t + 3 * eT          # count test picks count c_min
                okn &= (c + 1) * t - e > c * t + 3 * e            # minimiser window 2 eps' isolates c(F)
            okn &= t - e > 2 * e and e < 2 * e                    # arrow present iff estimate > 2 eps'
            okn &= t - e > e                                      # first-reveal argmax
            delta = e * h
            okn &= 2 * delta / (1 - delta) < Fr(1, 2 * M * (M - 1))
    ok(B, okn, "unit-free variant margins at eps' = 1/(50H)")
    INFO["F"] = True


# --------------------------------------------------------------------------- block G: constants
L2_54 = Fr(321929, 10 ** 6)       # >= log2(5/4)
L2_Q = Fr(74001, 10 ** 6)         # >= log2(20/19)


def lg_up(x):
    """rational upper bound on log2 x (x >= 1)."""
    y = ceil_fr(Fr(x) ** 32)
    return Fr(y.bit_length(), 32)


def own_majorant(k, H, lam, epsden=12):
    """upper bound of Need at fixed k for every L with L <= H/2, H >= 12800, lam >= log2 H."""
    q = rpow(QQ, k)
    rk = rpow(RHO, k)
    Rk = rpow(R59, k)
    nc = Fr(76252, 10000) * H * q + 1
    eT = Fr(1, 8 * H)
    e = Fr(1, epsden * H)
    bT = 13 + lam + L2_Q * k + Fr(2931, 1000)       # log2(4096 * 7.6253 H q^k) + 1
    bR = 13 + lam
    bE = 14 + 2 * lam                               # log2(16384 H L) + 1 with L <= H/2
    mT = (2 * rk + 2 * (Rk + 1) * eT / 3) / (eT * eT) * LNB * bT + 1
    mR = (2 * rk + 2 * (Rk + 1) * e / 3) / (e * e) * LNB * bR + 1
    mE = (2 * rk * RHO + 2 * (Rk * R59 + 1) * e / 3) / (e * e) * LNB * bE + 1
    Lp = Fr(3, 2) * H + 1
    W = (k * nc * (1 + mT) + 2 * (k + 1) ** 2 * nc + Lp * k * mR + (k + H / 2 + H * (k + 1)) * mE
         + 8 * (k + 2) ** 2 * Lp + 8 * H * H + 2 * H * H)
    if epsden == 50:            # repaired note: XREP' rounding term
        W += 16 * MCAP * (k + 2) ** 2 * (4 * H + 1)
    return 560000 * W / H ** 4


def block_G():
    B = "G"
    out = {}
    for epsden, tag in ((12, "XR"), (50, "UNIT")):
        best = (Fr(0), None)
        okNW = True
        for j in range(1, 6):
            for L in range(400, 12800):
                H = L << j
                if H >= 12800:
                    break
                v, p = need(L, j, epsden)
                okNW &= p["N"] * L <= p["W"] and p["W"] >= H ** 3
                if v > best[0]:
                    best = (v, (L, j, p["k"]))
        out[tag] = (float(best[0]), best[1])
        ok(B, okNW, "%s: N_blk L <= W_blk, W_blk >= H^3 on the exact range" % tag)
        if tag == "XR":
            ok(B, best[1] == (404, 1, 30) and Fr(100238, 10 ** 4) * 10 ** 9 < best[0] < Fr(100240, 10 ** 4) * 10 ** 9,
               "exact max 1.00239e10 at (404, 1), k = 30: %s" % (out[tag],))
            cap = 2 * 10 ** 10 if not MUT else 10 ** 10
        else:
            cap = 4 * 10 ** 10 if not MUT else 3 * 10 ** 10
        ok(B, best[0] < cap, "%s: exact Need below the constant" % tag)
        # monotone in the scale
        mono = True
        for L in (400, 404, 1000, 3999):
            prev = None
            for j in range(1, 9):
                p = par(L, L << j, epsden)
                t = (p["k"], p["N"], p["W"])
                if prev and not all(a <= b for a, b in zip(prev, t)):
                    mono = False
                prev = t
        ok(B, mono, "%s: parameters nondecreasing in the scale" % tag)
        # majorant region H >= 12800: k >= 42 and H >= (5/4)^k
        reg = True
        for L in (400, 401, 6400, 10 ** 5, 10 ** 7):
            for j in range(1, 50):
                H = L << j
                if H >= 12800:
                    k = min(klog(H), L // 2)
                    reg &= k >= 42 and Fr(5, 4) ** k <= H
        ok(B, reg, "majorant region: k >= 42, H >= (5/4)^k")
        dom = True
        for (L, j) in ((6400, 1), (6401, 1), (3200, 2), (1600, 3), (800, 4), (400, 5), (400, 7), (10 ** 4, 1), (10 ** 5, 3), (777, 6)):
            H = L << j
            v, p = need(L, j, epsden)
            dom &= v <= own_majorant(p["k"], Fr(H), lg_up(H), epsden)
        ok(B, dom, "%s: own majorant dominates the exact Need" % tag)
        G = {}
        G[42] = own_majorant(42, Fr(12800), lg_up(12800), epsden)
        for k in range(43, 401):
            Hk = max(Fr(12800), Fr(5, 4) ** k)
            lam = lg_up(12800) if Hk == 12800 else L2_54 * k
            G[k] = own_majorant(k, Hk, lam, epsden)
        mx = max(G.values())
        ok(B, mx < cap, "%s: own majorant below the constant on 42..400, max %.4e" % (tag, float(mx)))
        # tail k > 400 at H = (5/4)^k: every term is P(k) theta^k with theta <= 0.8 q rho < 0.8881,
        # P of degree <= 2; check the majorant against 560000 * C k^2 theta^k at sample points and C k^2 theta^k decreasing
        theta = Fr(4, 5) * QQ * RHO
        Cc = Fr(10 ** 4) * (Fr(epsden, 12) ** 2)
        tail_ok = theta < Fr(8881, 10000) and Fr(401, 400) ** 2 * Fr(8881, 10000) < 1
        for k in (401, 450, 600, 1000, 2000):
            Hk = Fr(5, 4) ** k
            tail_ok &= own_majorant(k, Hk, L2_54 * k, epsden) <= 560000 * Cc * k * k * theta ** k
        tail_ok &= 560000 * Cc * 401 * 401 * Fr(8881, 10000) ** 401 < 1
        ok(B, tail_ok, "%s: tail bound for k > 400" % tag)
        out[tag + "_G"] = (float(G[42]), float(mx))
    # unit-free constant vs the (50/12)^2 scaling
    ok(B, out["UNIT"][0] / out["XR"][0] < (50 / 12) ** 2 * 1.0001, "unit-free need within (50/12)^2 of XREP's")
    # §5 table
    want = {2001: (4000, 37, 203488, 3.04e11, 5.47e11, 8.65e11, 4.3e8, 1.8e16),
            5000: (8000, 40, 474676, 1.47e12, 2.67e12, 4.17e12, 8.3e8, 7.1e17),
            12000: (16000, 43, 1107277, 7.35e12, 1.30e13, 2.01e13, 1.7e9, 2.4e19),
            10 ** 5: (128000, 52, 14055094, 8.28e14, 1.50e15, 2.24e15, 2.2e10, 1.1e23)}
    tab_ok = True
    rows = []
    for h, wv in want.items():
        j = 1
        while (1000 << j) < h:
            j += 1
        H = 1000 << j
        p = par(1000, H)
        nfloor = 2 * 10 ** 10 / 52500 * h ** 4 * 3 / 1000
        row = (H, p["k"], p["Nc"], p["mT"], p["mR"], p["mE"], p["mE"] / h, nfloor)
        rows.append(row)
        tab_ok &= row[:3] == wv[:3]
        for a, b, tol in zip(row[3:], wv[3:], (0.006, 0.006, 0.006, 0.06, 0.06)):
            tab_ok &= abs(float(a) / b - 1) < tol
    ok(B, tab_ok, "§5 table")
    INFO["G"] = out


# --------------------------------------------------------------------------- explicit words (from the review's construction text)
def rword(rng, n):
    return [rng.choice(LET) for _ in range(n)]


def bump(S, p):
    S[p] = LET[(LET.index(S[p]) + 1) % 4]


def differ(S, p, q):
    """make the letters at p and q differ by moving the one at p to the next letter in ACGT order."""
    h = len(S)
    if S[p % h] == S[q % h]:
        bump(S, p % h)


def copy_piece(S, src, dst, ln):
    S[dst:dst + ln] = S[src:src + ln]


def w_O1():
    rng = random.Random(5071)
    S = rword(rng, 5000)
    copy_piece(S, 0, 2500, 999)
    differ(S, 3499, 999)
    differ(S, 2499, 4999)
    return "".join(S)


def w_O2():
    rng = random.Random(5072)
    S = rword(rng, 7000)
    Z = S[0:1200]
    S[1500:2100] = Z[0:600]
    S[2500:3100] = Z[300:900]
    S[3500:4100] = Z[600:1200]
    copy_piece(S, 4500, 5800, 900)
    return "".join(S)


def w_X1():
    rng = random.Random(50601)
    S = rword(rng, 8000)
    copy_piece(S, 0, 4000, 3000)
    differ(S, 7000, 3000)
    differ(S, 3999, 7999)
    return "".join(S)


def w_X2():
    rng = random.Random(50602)
    S = rword(rng, 12000)
    copy_piece(S, 0, 9000, 1500)
    differ(S, 10500, 1500)
    differ(S, 8999, 11999)
    copy_piece(S, 3000, 6000, 1500)
    differ(S, 7500, 4500)
    differ(S, 5999, 2999)
    return "".join(S)


def w_X3():
    rng = random.Random(50603)
    R = rword(rng, 1200)
    X = rword(rng, 800)
    Y = rword(rng, 2000)
    if Y[0] == X[0]:
        bump(Y, 0)
    if Y[-1] == X[-1]:
        bump(Y, len(Y) - 1)
    return "".join(R + X + R + X + R + Y)


def w_X4():
    rng = random.Random(50604)
    S = rword(rng, 9000)
    copy_piece(S, 0, 5000, 2500)
    differ(S, 7500, 2500)
    differ(S, 4999, 8999)
    for off in (1100, 1400, 1700, 2000, 2300):
        p = 5000 + off
        S[p] = LET[(LET.index(S[p]) + 1 + (off // 300) % 3) % 4]
    return "".join(S)


def w_N2():
    rng = random.Random(50605)
    S = rword(rng, 9000)
    copy_piece(S, 0, 5000, 2500)
    differ(S, 7500, 2500)
    differ(S, 4999, 8999)
    bump(S, 6250)
    return "".join(S)


def w_IL():
    rng = random.Random(50606)
    S = rword(rng, 12000)
    copy_piece(S, 0, 6000, 1500)
    differ(S, 7500, 1500)
    differ(S, 5999, 11999)
    copy_piece(S, 3000, 9000, 1500)
    differ(S, 10500, 4500)
    differ(S, 8999, 2999)
    return "".join(S)


def w_RUN():
    rng = random.Random(50607)
    S = rword(rng, 5000)
    S[1000:2002] = ["A"] * 1002
    if S[999] == "A":
        S[999] = "C"
    if S[2002] == "A":
        S[2002] = "G"
    return "".join(S)


def K_edge(L):
    a = L * L * 3307 ** L
    b = 3136 ** L
    k = max(L, math.isqrt(a // b))
    while k * k * b < a:
        k += 1
    while k > L and (k - 1) * (k - 1) * b >= a:
        k -= 1
    return k


def block_H():
    B = "H"
    L = 1000
    want = {"O1": (5000, 38, 2, 1, [1, 1], 4999), "X1": (8000, 40, 2, 2, [1, 1, 2], 5998),
            "X2": (12000, 42, 2, 4, [1, 1, 1, 1, 2, 2], 10996), "X3": (7200, 39, 3, 2, [1, 2, 3], 4998),
            "X4": (9000, 40, 2, 2, [1, 1, 2], 8898)}
    rows = {}
    K = K_edge(L)
    for name, fn in (("O1", w_O1), ("X1", w_X1), ("X2", w_X2), ("X3", w_X3), ("X4", w_X4)):
        S = fn()
        h = len(S)
        k = kS(h, L)
        f = class_facts(S, L, k)
        br, units, E = compact_graph(S, L)
        c5 = in_C506_best(S, L)
        got = (h, k, f["maxc"], len(br), sorted(u[2] for u in units), f["nverts"])
        rows[name] = got
        ok(B, got == want[name] if not (MUT and name == "X2") else got == want["X1"], "%s numbers %s" % (name, got))
        ok(B, f["krmu"] and f["U"] and f["maxc"] <= MCAP and c5 and not f["w1"], "%s in H_XR, fails (W1)" % name)
        ok(B, all(u[4] for u in units), "%s unitig multiplicity constant" % name)
        ok(B, 2 * L <= h < K and sorted(S.count(a) for a in LET)[-2] > 1, "%s range, not a^{h-1}c" % name)
    S = w_N2()
    T = list(S)
    T[1250], T[6250] = T[6250], T[1250]
    T = "".join(T)
    ok(B, sorted(windows(S, L)) == sorted(windows(T, L)) and canon_fast(S) != canon_fast(T), "N2 swap")
    ok(B, max(cnt(S, L - 1).values()) <= 2 and not in_C506_best(S, L), "N2 not in C_506")
    S = w_IL()
    mr = maximal_repeats(S, L)
    ok(B, mr is not None and interleave_any(mr, len(S)) and not in_C506_best(S, L), "IL interleaves, not in C_506")
    S = w_RUN()
    f = class_facts(S, L, kS(len(S), L))
    ok(B, in_C506_best(S, L) and not f["krmu"] and f["maxc"] == 4, "RUN: in C_506, (KRmu) fails, counts up to 4")
    S = w_O2()
    f = class_facts(S, L, kS(len(S), L))
    ok(B, f["w1"] and not f["krmu"], "O2: (W1), (KRmu) fails")
    w = "ababbabb"
    groups, key = member_bf_groups(reps("ab", 8), 3)
    ok(B, is_prim(w) and len(groups[key[canon(w)]]) == 1 and min(cnt(w, 2).values()) >= 2, "ababbabb: C_506(3), no count-1 window")
    INFO["H"] = rows


# --------------------------------------------------------------------------- block I: own exact-oracle XREP
class Orc:
    """exact counts + one fixed perturbation per (sample, pattern) inside the tolerance.
    Estimates are returned as integers scaled by D = 1000 h (8H) (eden H), so every comparison is exact."""

    def __init__(self, S, k, H, eden, mode, rng):
        self.S, self.h, self.k = S, len(S), k
        self.H, self.eden, self.mode, self.rng = H, eden, mode, rng
        self.D = 1000 * self.h * 8 * H * eden * H
        self.uT = self.D // (8 * H)           # eps_T scaled
        self.uE = self.D // (eden * H)        # eps scaled
        self.occ = defaultdict(list)
        for x in range(self.h):
            self.occ[cyc(S, x, k)].append(x)
        self.memo = {}

    def pert(self, key, tol, c):
        if key not in self.memo:
            if self.mode == "up":        # counts pushed up, the unit pushed down (relay sample)
                d = tol if c != 1 or key[0] != "R" else -tol
            elif self.mode == "down":
                d = -tol if c != 1 or key[0] != "R" else tol
            elif self.mode == "hi":
                d = tol
            elif self.mode == "lo":
                d = -tol
            else:
                d = tol * self.rng.randint(-999, 999) // 1000
            self.memo[key] = d
        return self.memo[key]

    def zT(self, v):
        c = len(self.occ.get(v, ()))
        return c * (self.D // self.h) + self.pert(("T", v), self.uT, c)

    def zR(self, v):
        c = len(self.occ.get(v, ()))
        return c * (self.D // self.h) + self.pert(("R", v), self.uE, c)

    def zE(self, v, o, b):
        c = sum(1 for y in self.occ.get(v, ()) if self.S[(y + o) % self.h] == b)
        return c * (self.D // self.h) + self.pert(("E", v, o, b), self.uE, c)


def hierholzer(adj, start, total):
    ptr = {x: 0 for x in adj}
    stack = [(start, None)]
    out = []
    while stack:
        x, e = stack[-1]
        if ptr[x] < len(adj[x]):
            b = adj[x][ptr[x]]
            ptr[x] += 1
            stack.append((x[1:] + b, x))
        else:
            stack.pop()
            if e is not None:
                out.append(e)
    out.reverse()
    return out if len(out) == total else None


def run_block(orc, cands, L, H, M=MCAP, unit=True):
    """one XREP block (unit=True: the note's algorithm; unit=False: the unit-free variant of the review).
    All estimates are integers scaled by orc.D; thresholds are scaled the same way."""
    k = min(klog(H), L // 2)
    eT = orc.uT
    e = orc.uE
    work = Counter()
    zs = [orc.zT(v) for v in cands]
    A = [i for i, z in enumerate(zs) if z > 2 * eT]
    if not A:
        return None, "A empty", work
    zmin = min(zs[i] for i in A)
    v = cands[min(i for i in A if zs[i] <= zmin + 2 * eT)]
    if unit:
        zss = orc.zR(v)
        if zss <= 0:
            return None, "unit", work

        def cnt_(z):
            return sum(1 for i in range(1, M + 2) if 2 * z > (2 * i - 1) * zss)
        conv = cnt_
    else:
        def conv(z):
            return z
    top = L if unit else L - 1
    V = list(v) + [max(LET, key=lambda b: (orc.zE(v, o, b), -LET.index(b))) for o in range(k, top)]
    F0 = "".join(V[:L - 1])
    arr = {F0: [conv(orc.zR(F0[s:s + k])) for s in range(L - k)]}
    work["relay"] += L - k
    order = [F0]
    arrows = {}
    qi = 0
    while qi < len(order):
        F = order[qi]
        qi += 1
        a = arr[F]
        work["vert"] += 1
        if unit:
            mu = min(a)
            if mu < 1 or mu > M:
                return None, "mu", work
            q = a.index(mu)
        else:
            amin = min(a)
            q = next(s for s in range(len(a)) if a[s] <= amin + 2 * e)
        kap = F[q:q + k]
        o = L - 1 - q
        est = {b: orc.zE(kap, o, b) for b in LET}
        work["reveal"] += 4
        if unit:
            mb = {b: cnt_(z) for b, z in est.items()}
            if sum(mb.values()) != mu:
                return None, "sum", work
        else:
            mb = {b: z for b, z in est.items() if z > 2 * e}
        for b in LET:
            if b in mb and mb[b] != 0:
                arrows[(F, b)] = mb[b]
                ch = F[1:] + b
                if ch not in arr:
                    arr[ch] = a[1:] + [conv(orc.zR(ch[L - 1 - k:]))]
                    work["relay"] += 1
                    order.append(ch)
                    if len(order) > H:
                        return None, "vertex cap", work
    if not unit:
        rc = reconstruct({e_: Fr(z) for e_, z in arrows.items()}, M)
        if max(rc.values()) > M:
            return None, "count above M", work
        arrows = rc
    hh = sum(arrows.values())
    if hh <= L or hh > H:
        return None, "length", work
    din = Counter()
    dout = Counter()
    adj = defaultdict(list)
    for (F, b), m in sorted(arrows.items()):
        dout[F] += m
        din[F[1:] + b] += m
        adj[F] += [b] * m
    for x in arr:
        adj.setdefault(x, [])
    if any(din[x] != dout[x] for x in arr):
        return None, "unbalanced", work
    circ = hierholzer(dict(adj), F0, hh)
    if circ is None:
        return None, "disconnected", work
    return canon_fast("".join(x[0] for x in circ)), dict(h=hh, verts=len(arr)), work


def scale0(L, h):
    j = 1
    while (L << j) < h:
        j += 1
    return j


def make_cands(S, k, rng, unit=True):
    h = len(S)
    c = Counter(cyc(S, x, k) for x in range(h))
    out = [cyc(S, rng.randrange(h), k) for _ in range(20)]
    out += ["".join(rng.choice(LET) for _ in range(k)) for _ in range(6)]
    cmin = min(c.values())
    target = 1 if unit else cmin
    pool = [x for x in range(h) if c[cyc(S, x, k)] == target]
    if pool:
        out.insert(rng.randrange(len(out) + 1), cyc(S, rng.choice(pool), k))
    return out


def small_member_pool(rng, L, n):
    """random small members of the four shapes (one repeat, two repeats, a triple repeat, a near-exact repeat)."""
    pool = []
    tries = 0
    while len(pool) < n and tries < 60 * n:
        tries += 1
        t = tries % 4
        if t == 0:
            r = rng.randint(L - 1, 2 * L)
            h = 2 * r + rng.randint(2 * L, 4 * L)
            S = rword(rng, h)
            b = rng.randint(r + 2, h - r - 1)
            copy_piece(S, 0, b, r)
            differ(S, b + r, r)
            differ(S, b - 1, h - 1)
        elif t == 1:
            r1, r2 = rng.randint(L - 1, L + 4), rng.randint(L - 1, L + 4)
            h = 2 * (r1 + r2) + rng.randint(4 * L, 6 * L)
            S = rword(rng, h)
            g = (h - 2 * (r1 + r2)) // 5
            p = [g, 2 * g + r1, 3 * g + r1 + r2, 4 * g + r1 + 2 * r2]
            if rng.random() < 0.5:
                copy_piece(S, p[0], p[3], r1)
                copy_piece(S, p[1], p[2], r2)
            else:
                copy_piece(S, p[0], p[1], r1)
                copy_piece(S, p[2], p[3], r2)
        elif t == 2:
            R = rword(rng, rng.randint(L - 1, L + 3))
            X = rword(rng, rng.randint(L, 2 * L))
            Y = rword(rng, rng.randint(2 * L, 3 * L))
            S = R + X + R + X + R + Y
        else:
            ln = 2 * L + rng.randint(0, L)
            h = 2 * ln + rng.randint(2 * L, 3 * L)
            S = rword(rng, h)
            b = ln + rng.randint(L, 2 * L)
            copy_piece(S, 1, b, ln)
            off = L + rng.randint(0, 3)
            while off < ln - 1:
                bump(S, b + off)
                off += rng.randint(2, max(3, L // 2 - 1))
        S = "".join(S)
        if member_xr(S, L, kS(len(S), L)):
            pool.append((t, S))
    return pool


def block_I():
    B = "I"
    rng = random.Random(20261224)
    runs = 0
    shapes = Counter()
    wb = True
    for L in (10, 12, 16, 20, 24):
        for t, S in small_member_pool(rng, L, 6):
            shapes[t] += 1
            h = len(S)
            j0 = scale0(L, h)
            for mult in (0, 2):
                H = L << (j0 + mult)
                k = min(klog(H), L // 2)
                for unit in (True, False):
                    for mode in ("up", "down", "hi", "lo", "rand"):
                        orc = Orc(S, k, H, 12 if unit else 50, mode, rng)
                        w, info, work = run_block(orc, make_cands(S, k, rng, unit), L, H, unit=unit)
                        runs += 1
                        ok(B, w == canon_fast(S), "oracle L=%d h=%d H=%d unit=%s %s: %s" % (L, h, H, unit, mode, info))
                        wb &= work["vert"] <= h and work["relay"] <= L - k + h and work["reveal"] <= 4 * h
    ok(B, all(shapes[t] > 0 for t in range(4)), "every shape present %s" % dict(shapes))
    ok(B, wb, "work counters within (L - k + h) relay and 4h reveal estimates")
    # members of C_506 without a count-1 window that satisfy (KRmu) (found by brute force at L = 3):
    # the unit-free variant rebuilds them; XREP itself refuses them (no unit)
    nofree = 0
    tr = str.maketrans("abc", "ACG")
    for w0 in ("ababacac", "ababcbcb", "acacbcbc"):
        w = w0.translate(tr)
        L = 3
        f = class_facts(w, L, 1)
        ok(B, in_C506_best(w, L) and not f["U"] and f["krmu"] and f["maxc"] <= MCAP, "%s: C_506, (KRmu), no count-1 window" % w)
        for mult in (0, 2):
            H = L << (scale0(L, len(w)) + mult)
            k = min(klog(H), L // 2)
            for mode in ("up", "down", "hi", "lo", "rand"):
                r = run_block(Orc(w, k, H, 50, mode, rng), make_cands(w, k, rng, False), L, H, unit=False)
                r2 = run_block(Orc(w, k, H, 12, mode, rng), make_cands(w, k, rng, True), L, H, unit=True)
                ok(B, r[0] == canon_fast(w) and r2[0] is None, "unit-free variant rebuilds %s; XREP refuses it" % w)
                nofree += 1
    INFO["I_nofree"] = nofree
    # non-members: the loops stay within the caps
    nb = True
    for L in (10, 16):
        for _ in range(20):
            h = rng.randint(L + 1, 6 * L)
            S = "".join(rng.choice("AC") for _ in range(h))
            H = L << scale0(L, h)
            k = min(klog(H), L // 2)
            orc = Orc(S, k, H, 12, "rand", rng)
            w, info, work = run_block(orc, make_cands(S, k, rng), L, H)
            nb &= work["vert"] <= H + 1 and work["relay"] <= L - k + H + 1
    ok(B, nb, "non-members: vertex cap and relay counts respected")
    # the L = 1000 members, one run each (worst-case mode), both variants for O1
    big = []
    for name, fn, mode in (("O1", w_O1, "up"), ("X1", w_X1, "down"), ("X2", w_X2, "rand"), ("X3", w_X3, "up"), ("X4", w_X4, "rand")):
        S = fn()
        L = 1000
        H = L << scale0(L, len(S))
        k = min(klog(H), L // 2)
        orc = Orc(S, k, H, 12, mode, rng)
        w, info, work = run_block(orc, make_cands(S, k, rng), L, H)
        ok(B, w == canon_fast(S), "%s oracle at L = 1000: %s" % (name, info))
        big.append((name, info.get("verts") if isinstance(info, dict) else info))
        if name == "O1":
            orc = Orc(S, k, H, 50, "up", rng)
            w, info, work = run_block(orc, make_cands(S, k, rng, False), L, H, unit=False)
            ok(B, w == canon_fast(S), "O1 unit-free variant at L = 1000: %s" % (info,))
    if MUT:
        S = small_member_pool(random.Random(3), 12, 1)[0][1]
        H = 12 << scale0(12, len(S))
        k = min(klog(H), 6)
        orc = Orc(S, k, H, 8, "up", rng)     # eps = 1/(8H): rounding not exact
        w, info, work = run_block(orc, make_cands(S, k, rng), 12, H)
        ok(B, w == canon_fast(S) and info == "never", "mutant: coarse eps still works")
    INFO["I"] = (runs, dict(shapes), big)


# --------------------------------------------------------------------------- block J: Proposition R3X
def counter_blocks(bits):
    return ["GG" + "".join("C" if (t >> (bits - 1 - i)) & 1 else "A" for i in range(bits)) for t in range(1 << bits)]


def replaced(bits, src, dst, r):
    b = counter_blocks(bits)
    return b[:dst] + b[src:src + r] + b[dst + r:]


def block_J():
    B = "J"
    L = 400
    bits, src, dst, r = 20, 1000, 500000, 19
    blocks = replaced(bits, src, dst, r)
    S = "".join(blocks)
    h = len(S)
    K = K_edge(L)
    ok(B, h == 22 * 2 ** 20 == 23068672 and K == 16356417 and K <= h < 64 * K, "h, K(400) <= h < 64K")
    ok(B, h ** 4 < L * 4 ** L if not MUT else h ** 4 >= L * 4 ** L, "not (D)")
    ok(B, kS(h, L) == 75 and 21 + 22 <= 75, "k_S = 75 >= 43")
    ok(B, S.count("G") == 2 * len(blocks) and S[0::22].count("G") == len(blocks) and S[1::22].count("G") == len(blocks),
       "G only in separators")
    bc = Counter(blocks)
    ok(B, all(bc[x] == 2 for x in blocks[src:src + r]) and sum(1 for v in bc.values() if v == 2) == r
       and max(bc.values()) == 2 and len(bc) == len(blocks) - r, "block multiplicities")
    # windows whose full blocks are all doubled lie near the two runs; check them directly.
    # A window of 399 letters has at least 17 full blocks; if all are doubled, its first full block is in a run.
    def region(t0, t1):
        a = 22 * t0 - 21
        return a, 22 * t1 + 21
    lo1, hi1 = region(src, src + r)
    lo2, hi2 = region(dst, dst + r)
    starts = [x for x in range(lo1, hi1 - 397)] + [x for x in range(lo2, hi2 - 397)]
    fw = {}
    for x in starts:
        fw.setdefault(S[x:x + 399], []).append(x)
    c2 = [x for x in starts if len(fw[S[x:x + 399]]) == 2]
    # count-2 windows: consecutive starts in each run, partners shifted by the same amount (one maximal repeat)
    shifts = set()
    for x in c2:
        p = [y for y in fw[S[x:x + 399]] if y != x][0]
        shifts.add((p - x) % h)
    one = len(shifts) == 2 and all(c2[i + 1] - c2[i] == 1 for i in range(len(c2) // 2 - 1))
    ok(B, one and len(c2) % 2 == 0 and len(c2) > 0, "count-2 windows: one maximal repeat (%d windows)" % len(c2))
    # every other window near the runs: count 1, and a certificate of <= 43 letters that occurs once.
    # A pattern that contains a full block occurs only grid-aligned (GG only at separators), so its count is
    # the number of grid places of that block with matching neighbours.
    where = defaultdict(list)
    for t_, b_ in enumerate(blocks):
        if bc[b_] == 2:
            where[b_].append(t_)

    def count_aligned(pre, t_, suf):
        b_ = blocks[t_]
        if bc[b_] == 1:
            return 1
        return sum(1 for g in where[b_] if S[22 * g - len(pre):22 * g] == pre and S[22 * g + 22:22 * g + 22 + len(suf)] == suf)
    certok = True
    ncert = 0
    for x in starts:
        win = S[x:x + 399]
        fb0 = cdiv(x, 22)
        fb1 = (x + 399) // 22 - 1
        if fb1 - fb0 + 1 < 17:
            certok = False
        if len(fw[win]) == 2:
            certok &= all(bc[blocks[t_]] == 2 for t_ in range(fb0, fb1 + 1))
            continue
        if any(bc[blocks[t_]] == 1 for t_ in range(fb0, fb1 + 1)):
            continue
        lam = S[x:22 * fb0]
        pi = S[22 * (fb1 + 1):x + 399]
        if count_aligned(lam, fb0, "") == 1 and len(lam) + 22 <= 43:
            ncert += 1
        elif count_aligned("", fb1, pi) == 1 and len(pi) + 22 <= 43:
            ncert += 1
        else:
            certok = False
    ok(B, certok and ncert > 0, "windows near the runs: >= 17 full blocks; count-1 windows certified by <= 43 letters (%d)" % ncert)
    # scaled analogs (the review's text: C_8 with blocks 150..189 replaced by copies of 20..59; C_10 with 700..739 by 100..139)
    res = []
    for (bb, s0, d0, rr) in ((8, 20, 150, 40), (10, 100, 700, 40)):
        T = "".join(replaced(bb, s0, d0, rr))
        k = kS(len(T), L)
        f = class_facts(T, L, k)
        ok(B, f["krmu"] and f["U"] and f["maxc"] == 2 and not f["w1"] and in_C506_best(T, L), "scaled analog C_%d" % bb)
        mr = maximal_repeats(T, L)
        ok(B, mr is not None and len(mr) == 1, "C_%d: one maximal repeat" % bb)
        res.append((bb, len(T), k, f["nverts"]))
    INFO["J"] = (h, len(c2), res)


# --------------------------------------------------------------------------- block K: repository facts
def block_K():
    B = "K"
    here = os.path.dirname(os.path.abspath(__file__))
    cands = [here, os.path.join(here, "repo", "docs", "research")]
    rd = next((c for c in cands if os.path.isfile(os.path.join(c, "tournament-composition-506.md"))), None)
    ok(B, rd is not None, "docs/research found")
    if rd is None:
        return
    tc = open(os.path.join(rd, "tournament-composition-506.md"), encoding="utf-8").read()
    c3 = open(os.path.join(rd, "composition3-promise-506.md"), encoding="utf-8").read()
    lm = open(os.path.join(rd, "long-genome-marker-proposer-506.md"), encoding="utf-8").read()
    ok(B, "ec(G_g) = prod_{x} m_x!" in tc and "repair R-TC-2" in tc and "for **primitive** `g`" in tc,
       "Lemma 2: primitive g, ec = prod m!")
    ok(B, "whose own-length `L`-spectrum fibre is a singleton" in c3, "C_506 is defined by the own-length fibre")
    ok(B, "PASS with repairs R-LM-1..R-LM-8" in lm and "`k = 42 + 1 = 43`" in lm, "LMARK merged and audited, family 43")
    np_ = open(os.path.join(rd, "near-power-proposer-506.md"), encoding="utf-8").read()
    ok(B, "TWIN" in np_ and "retire" in np_, "TWIN retired by the near-power note")
    R44 = 71.7996 + 6 * math.log2(44 / 16)
    ok(B, R44 <= 80.56 and (not MUT), "R(44) <= 80.56")
    INFO["K"] = round(R44, 4)


BLOCKS = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E), ("F", block_F),
          ("G", block_G), ("H", block_H), ("I", block_I), ("J", block_J), ("K", block_K)]


def main():
    failed = set()
    for name, fn in BLOCKS:
        before = len(BAD)
        try:
            fn()
        except Exception as ex:
            BAD.append((name, "exception %r" % (ex,)))
        if len(BAD) > before:
            failed.add(name)
    if MUT:
        print("MUTATION: %d/%d blocks caught" % (len(failed), len(BLOCKS)))
        missed = [n for n, _ in BLOCKS if n not in failed]
        if missed:
            print("  missed:", missed)
            sys.exit(2)
        sys.exit(1)
    if BAD:
        for b, m in BAD[:40]:
            print("FAIL [%s] %s" % (b, m))
        sys.exit(1)
    print("OK: %d checks passed (%d blocks); %s" % (N_OK[0], len(BLOCKS), INFO))
    sys.exit(0)


if __name__ == "__main__":
    main()
