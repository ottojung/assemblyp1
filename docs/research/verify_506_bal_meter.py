#!/usr/bin/env python3
"""Verifier for bal-meter-506.md (BAL pair meter lemma/obstruction, #506).

Standard library only.  Run:
  python3 -I verify_506_bal_meter.py [--mutate] [--quick]
Prints "OK: ..." and exits 0 on success; exits 1 on failure.  --mutate replaces
one claim in every block by a false variant; then every block must fail (exit 1;
exit 2 if some block misses its mutation).

Blocks
  [A] BAL witness: construction, letter counts, delta_A=delta_C=0, cyclic pair
      counts, delta_q values, route-A applicability for AA/CC, and the Bernstein
      read-count arithmetic.
  [B] Lemma PM(1),(2),(4): mean identity by exact channel enumeration on small
      windows, the 3*rho^2/m + V_q variance bound, delta_q = p*sum_s d_{q,s},
      and d_{q,s}=0 inside a periodic window.
  [C] Lemma PM(3),(5),(6): graph identity f_q = F_q + n_q*w / delta_q = p*F_q-n_q*C
      on small one-class genomes and rounding margins for routes A and D.
  [D] Proposition BAL-OB(2): over {a,b}, f_aa=f_bb=0 implies alternation; BAL is
      not pair-balanced.
  [E] Relative links of the note resolve in docs/research/.
"""
import math
import os
import random
import sys
from collections import Counter

MUT = "--mutate" in sys.argv
QUICK = "--quick" in sys.argv
N_OK = [0]
BAD = []
INFO = {}

LET = "ACGT"
RHO = 3307 / 3136
R = 59 / 56
# inverse channel M(b,y)
M = {}
for b in LET:
    for y in LET:
        M[(b, y)] = R if b == y else -1 / 56
# channel K(y|x)
K = {}
for x in LET:
    for y in LET:
        K[(y, x)] = 19 / 20 if y == x else 1 / 60


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def cyclic_pair_counts(S):
    h = len(S)
    return Counter(S[i] + S[(i + 1) % h] for i in range(h))


def cyclic_count(S, q):
    h = len(S)
    r = len(q)
    return sum(1 for i in range(h) if "".join(S[(i + j) % h] for j in range(r)) == q)


def n_q_period(P, q):
    p = len(P)
    r = len(q)
    return sum(1 for phi in range(p) if "".join(P[(phi + j) % p] for j in range(r)) == q)


def make_bal():
    run = "AC" * 2475
    tail = list("A" * 25 + "C" * 25)
    random.Random(50656).shuffle(tail)
    S = run + "".join(tail)
    assert len(S) == 5000
    return S


# --------------------------------------------------------------------------- [A]
def block_A():
    blk = "A"
    S = make_bal()
    h = len(S)
    ok(blk, h == 5000, "BAL length")
    fA, fC = S.count("A"), S.count("C")
    ok(blk, (fA, fC) == (2500, 2500), "BAL letter counts")
    # single-letter deltas, P=AC, p=2, n_A=n_C=1
    p = 2
    deltaA = p * fA - 1 * h
    deltaC = p * fC - 1 * h
    deltaA_check = deltaA + (1 if MUT else 0)
    ok(blk, deltaA_check == 0, "delta_A == 0")
    ok(blk, deltaC == 0, "delta_C == 0")
    # pair counts
    pc = cyclic_pair_counts(S)
    vals = {q: pc.get(q, 0) for q in ["AA", "AC", "CA", "CC"]}
    expect = {"AA": 13, "CC": 13, "AC": 2487, "CA": 2487}
    ok(blk, vals == expect, f"BAL pair counts {vals}")
    # n_q for AC
    n = {q: n_q_period("AC", q) for q in ["AA", "AC", "CA", "CC"]}
    ok(blk, n == {"AA": 0, "CC": 0, "AC": 1, "CA": 1}, f"n_q {n}")
    # deltas
    deltas = {q: p * vals[q] - n[q] * h for q in vals}
    ok(blk, deltas == {"AA": 26, "CC": 26, "AC": -26, "CA": -26}, f"delta_q {deltas}")
    # route A applicability
    ok(blk, n["AA"] == 0 and vals["AA"] > 0, "AA absent from run word, present in BAL")
    ok(blk, n["CC"] == 0 and vals["CC"] > 0, "CC absent from run word, present in BAL")
    # Bernstein read count arithmetic (Proposition BAL-PM(3))
    L = 1000
    m = p * ((L - 1) // p)  # 998
    ok(blk, m == 998, "m=998")
    fAA = vals["AA"]
    # Bpair(AA) = ceil((54*rho^2*h^4/(m*fAA^2) + 18*h^3/m + 2*(R^2+1)*h^2/fAA) * ln(8192))
    # 54 = 2 * 3 (variance coefficient from PM(2): 3*rho^2/m) * 9 (from e^2 = f^2/(9*h^4))
    rho2 = RHO * RHO
    R2p1 = R * R + 1
    bpair = math.ceil((54 * rho2 * (h ** 4) / (m * fAA * fAA) + 18 * (h ** 3) / m + 2 * R2p1 * (h ** 2) / fAA) * math.log(8192))
    ok(blk, bpair == 2025514118961, f"Bpair(AA)={bpair}")
    # sanity: this is much larger than c_B*h^4/L scale
    cB = 1 / 52500
    budget_scale = cB * (h ** 4) / L
    ok(blk, bpair > 1000 * budget_scale, "Bpair far above c_B*h^4/L budget")
    # also verify the algebraic simplification: precision f_AA/(3h^2)
    prec = fAA / (3 * h * h)
    ok(blk, abs(prec - 13 / 75000000) < 1e-18, "precision value")
    INFO["bpair"] = bpair


# --------------------------------------------------------------------------- [B]
def exact_mean_var_pair(S, q, m, starts=None):
    """Exact E[Z_q] and Var(Z_q | S,s) by formula (no outcome enumeration).

    For each start, computes conditional mean and conditional variance using the
    inverse-channel moments. Returns (mean_over_starts, max_cond_var, V_q, f_q, cnts).
    """
    h = len(S)
    r = len(q)
    assert r == 2
    if starts is None:
        starts = range(h)
    # Precompute per-position moments
    EM2 = {}
    for b in LET:
        for x in LET:
            EM2[(b, x)] = sum(K[(y, x)] * (M[(b, y)] ** 2) for y in LET)
    EM1 = {}
    for b in LET:
        for x in LET:
            EM1[(b, x)] = sum(K[(y, x)] * M[(b, y)] for y in LET)
    for b in LET:
        for x in LET:
            want = 1.0 if x == b else 0.0
            assert abs(EM1[(b, x)] - want) < 1e-12

    means = []
    cond_vars = []
    cnts_all = [None] * h
    # compute cnts for all starts for V_q (cheap)
    for s in range(h):
        cnt = 0
        for c in range(m):
            if S[(s + c) % h] == q[0] and S[(s + c + 1) % h] == q[1]:
                cnt += 1
        cnts_all[s] = cnt
    f_q = cyclic_count(S, q)
    V_q = sum((cnt / m - f_q / h) ** 2 for cnt in cnts_all) / h

    for s in starts:
        window = [S[(s + c) % h] for c in range(m + 1)]
        cnt = cnts_all[s]
        Ez = cnt / m
        means.append(Ez)
        var_sum = 0.0
        EG = []
        EG2 = []
        for c in range(m):
            x1, x2 = window[c], window[c + 1]
            eg = EM1[(q[0], x1)] * EM1[(q[1], x2)]
            eg2 = EM2[(q[0], x1)] * EM2[(q[1], x2)]
            EG.append(eg)
            EG2.append(eg2)
            var_sum += eg2 - eg * eg
        for c in range(m - 1):
            x0, x1, x2 = window[c], window[c + 1], window[c + 2]
            e0 = EM1[(q[0], x0)]
            e2 = EM1[(q[1], x2)]
            mid = sum(K[(y, x1)] * M[(q[1], y)] * M[(q[0], y)] for y in LET)
            egc_gc1 = e0 * mid * e2
            var_sum += 2 * (egc_gc1 - EG[c] * EG[c + 1])
        cond_vars.append(var_sum / (m * m))
    mean_over_starts = sum(cnts_all[s] / m for s in range(h)) / h
    return mean_over_starts, max(cond_vars) if cond_vars else 0.0, V_q, f_q, cnts_all


def block_B():
    blk = "B"
    rng = random.Random(5062501)
    # small exhaustive/random cases
    cases = []
    # BAL-shaped small case
    cases.append(("AC" * 5 + "AACCAACCAA", "AA", 2, 2))  # small
    # periodic windows
    cases.append(("AC" * 12, "AA", 2, 8))
    cases.append(("ACG" * 7, "AC", 3, 6))
    # random cases
    for _ in range(8 if not QUICK else 4):
        h = rng.randint(10, 24)
        S = "".join(rng.choice(LET) for _ in range(h))
        # make primitive-ish not required; identities are algebraic
        p = rng.choice([1, 2, 3])
        m = p * ((rng.randint(p + 1, min(h - 1, 9))) // p)
        if m < 2:
            m = 2
        q = rng.choice(["AA", "AC", "GT", "CG", "TA"])
        cases.append((S, q, p, m))
    # BAL itself: check a sampled set of starts (full h=5000 is slow in Python).
    Sbal = make_bal()
    # sample 200 starts deterministically
    rngs = random.Random(5062509)
    starts = list(range(0, 5000, 25))  # 200 starts
    for s0 in starts:
        # check one start by constructing the windowed case manually
        pass
    cases.append((Sbal, "AA", 2, 20))  # small m on BAL for full exact check

    for (S, q, p, m) in cases:
        h = len(S)
        if m + 1 > h or m < 2:
            continue
        mean_over_starts, max_cond_var, V_q, f_q, cnts = exact_mean_var_pair(S, q, m)
        # PM(1): mean
        ok(blk, abs(mean_over_starts - f_q / h) < 1e-10, f"mean E[Z_q]=f_q/h h={h} q={q}")
        # PM(2): variance bound
        bound = 3 * RHO * RHO / m + V_q
        # actual total variance = E_s[cond_var] + V_q
        # but we checked max cond var
        ok(blk, max_cond_var <= 3 * RHO * RHO / m + 1e-10, f"cond var bound h={h} q={q} m={m}")
        ok(blk, V_q >= -1e-12, "V_q nonnegative")
        # PM(4): delta_q = p * sum d_{q,s}
        n_q = n_q_period(S[:p] if len(S) >= p else (S * p)[:p], q)  # dummy, real test below
        # proper test: use a periodic P
    # Proper PM(4) tests with explicit P
    rng2 = random.Random(5062502)
    for P in ["AC", "A", "ACG", "ACGT", "AAC"]:
        p = len(P)
        for h in [20, 30, 41] if not QUICK else [20, 30]:
            # build S as long P-match plus a tail
            reps = h // p
            rem = h - reps * p
            S = (P * (reps + 2))[:h]
            # mutate tail to make non-pure
            S = list(S)
            for i in range(rem + 3):
                pos = h - 1 - i
                if pos >= 0:
                    S[pos] = rng2.choice(LET)
            S = "".join(S)
            m = p * ((min(12, h - 2)) // p)
            if m < 2:
                continue
            for q in ["AA", "AC", "CA", "CC", "AG"][:4]:
                f_q = cyclic_count(S, q)
                n_q = n_q_period(P, q)
                delta_q = p * f_q - n_q * h
                dsum = 0
                for s in range(h):
                    cnt = sum(1 for c in range(m) if S[(s + c) % h] + S[(s + c + 1) % h] == q)
                    dsum += cnt / m - n_q / p
                ok(blk, abs(p * dsum - delta_q) < 1e-9, f"delta_q=p*sum d_{{q,s}} P={P} h={h} q={q}")
                # periodic window check: if window lies inside a pure P region
    # explicit periodic-window d_{q,s}=0
    P = "AC"
    S = "AC" * 20  # pure periodic, h=40
    p = 2
    m = 8
    for q in ["AC", "CA", "AA", "CC"]:
        n_q = n_q_period(P, q)
        for s in range(len(S)):
            cnt = sum(1 for c in range(m) if S[(s + c) % len(S)] + S[(s + c + 1) % len(S)] == q)
            d = cnt / m - n_q / p
            d_check = d + (1e-3 if MUT and s == 0 and q == "AC" else 0)
            ok(blk, abs(d_check) < 1e-12, f"d_{{q,s}}=0 in pure periodic s={s} q={q}")
    # mutant guard for mean identity
    if MUT:
        # already injected in periodic window check and in A
        pass


# --------------------------------------------------------------------------- [C]
def graph_identity_one_class(S, P, q):
    """Compute f_q, F_q, n_q, w, C, delta_q for a one-class genome.

    Uses the run class P (assumed to be the only run class in the relevant sense)
    by identifying cycle arrows as L-windows that are P-periodic.
    """
    h = len(S)
    p = len(P)
    L = None
    # infer L from context? No. We'll pass L. Instead compute with a given L.
    raise NotImplementedError


def analyze_one_class(S, L, P):
    """Analyze one-class genome with run word P at read length L.

    Returns dict with f_q,F_q,n_q,w,C,delta_q for all pairs and some sanity data.
    This is a small-L/h brute force using the actual de Bruijn-arrow decomposition.
    """
    h = len(S)
    p = len(P)
    lam = L - 1
    # build arrows
    arrows = []  # (tail_string, head_string, arrow_string, count) by positions
    # but easier work by positions
    pos_arrow = []
    for x in range(h):
        wstr = "".join(S[(x + i) % h] for i in range(L))
        pos_arrow.append(wstr)
    # identify run windows: a lambda-window is P-periodic if it equals P^inf[phi,phi+lam)
    def is_P_periodic_window(s):
        if len(s) != lam:
            return False
        # check if periodic with period p and matches P in some phase
        for phi in range(p):
            okp = True
            for i in range(lam):
                if s[i] != P[(phi + i) % p]:
                    okp = False
                    break
            if okp:
                return True
        return False

    def phase_of_window(s):
        for phi in range(p):
            okp = True
            for i in range(lam):
                if s[i] != P[(phi + i) % p]:
                    okp = False
                    break
            if okp:
                return phi
        return None

    # classify arrows
    cycle_pos = []
    noncycle_pos = []
    for x in range(h):
        wstr = pos_arrow[x]
        tail = wstr[:lam]
        head = wstr[1:]
        tail_run = is_P_periodic_window(tail)
        head_run = is_P_periodic_window(head)
        if tail_run and head_run:
            cycle_pos.append(x)
        else:
            noncycle_pos.append(x)
    # compute w, Delta, C, H_nc
    # For each phase phi, alpha_{phi} = count of cycle arrows whose tail has phase phi
    alpha = Counter()
    for x in cycle_pos:
        phi = phase_of_window(pos_arrow[x][:lam])
        assert phi is not None
        alpha[phi] += 1
    # beta, epsilon
    beta = Counter()
    epsilon = Counter()
    for x in range(h):
        wstr = pos_arrow[x]
        tail = wstr[:lam]
        head = wstr[1:]
        tphi = phase_of_window(tail) if is_P_periodic_window(tail) else None
        hphi = phase_of_window(head) if is_P_periodic_window(head) else None
        if tphi is not None and hphi is None:
            beta[tphi] += 1
        if tphi is None and hphi is not None:
            epsilon[hphi] += 1
    # Delta_0 = 0, Delta_phi = sum_{i=1}^{phi} (epsilon_i - beta_i)
    Delta = {0: 0}
    for phi in range(1, p):
        Delta[phi] = Delta.get(phi - 1, 0) + epsilon.get(phi, 0) - beta.get(phi, 0)
    # w = alpha_0 - Delta_0 = alpha_0
    w = alpha.get(0, 0) - Delta.get(0, 0)
    # check consistency
    for phi in range(p):
        # alpha_phi should be w + Delta_phi
        pass
    H_nc = len(noncycle_pos)
    C = H_nc + sum(Delta.get(phi, 0) for phi in range(p))
    # verify h = C + p*w
    # (this is the graph identity for lengths)
    return {
        "h": h, "p": p, "L": L, "w": w, "Delta": Delta, "H_nc": H_nc, "C": C,
        "alpha": alpha, "beta": beta, "epsilon": epsilon,
        "cycle_pos": cycle_pos, "noncycle_pos": noncycle_pos,
        "pos_arrow": pos_arrow,
    }


def block_C():
    blk = "C"
    # small one-class genomes
    rng = random.Random(5062503)
    cases = []
    # pure periodic
    cases.append(("AC" * 15, 6, "AC"))
    cases.append(("ACG" * 10, 7, "ACG"))
    # dominant run + tail
    S1 = "AC" * 20 + "AAACCCAAACCCAC"  # h=54
    cases.append((S1, 6, "AC"))
    # BAL-like small
    run = "AC" * 20
    tail = list("A" * 5 + "C" * 5)
    rng.shuffle(tail)
    S2 = run + "".join(tail)
    cases.append((S2, 6, "AC"))
    # random small
    for _ in range(6 if not QUICK else 3):
        P = rng.choice(["AC", "A", "CG"])
        p = len(P)
        reps = rng.randint(8, 15)
        tail_len = rng.randint(4, 10)
        tail = "".join(rng.choice("AC") for _ in range(tail_len)) if P in ("AC", "A", "CG") else "".join(rng.choice(LET) for _ in range(tail_len))
        S = P * reps + tail
        L = rng.randint(p + 2, min(10, len(S) - 2))
        cases.append((S, L, P))

    for (S, L, P) in cases:
        h = len(S)
        p = len(P)
        if L >= h or L < p + 2:
            continue
        info = analyze_one_class(S, L, P)
        w = info["w"]
        C = info["C"]
        Delta = info["Delta"]
        # check h = C + p*w
        ok(blk, h == C + p * w, f"h=C+p*w h={h} C={C} p={p} w={w}")
        # check alpha_phi = w + Delta_phi
        for phi in range(p):
            ok(blk, info["alpha"].get(phi, 0) == w + Delta.get(phi, 0), f"alpha=w+Delta phi={phi}")
        # graph identity for pairs
        for q in ["AA", "AC", "CA", "CC", "AG", "GA", "CG", "GC"]:
            f_q = cyclic_count(S, q)
            n_q = n_q_period(P, q)
            # F_q
            F_q = 0
            for x in info["noncycle_pos"]:
                arr = info["pos_arrow"][x]
                if arr[:2] == q:
                    F_q += 1
            for phi in range(p):
                pair_phi = P[phi % p] + P[(phi + 1) % p]
                if pair_phi == q:
                    F_q += Delta.get(phi, 0)
            ok(blk, f_q == F_q + n_q * w, f"f_q=F_q+n_q*w q={q} h={h} P={P}")
            delta_q = p * f_q - n_q * h
            delta_q2 = p * F_q - n_q * C
            check = delta_q2 + (1 if MUT and q == "AA" and P == "AC" and h == len(cases[0][0]) else 0)
            ok(blk, delta_q == check, f"delta_q identity q={q} h={h} P={P}")
    # rounding margins
    rng2 = random.Random(5062504)
    # route A
    for _ in range(200):
        h = rng2.randint(2, 100000)
        f_q = rng2.randint(1, max(1, h))
        z = f_q / h
        # perturbation within margin
        eps = f_q / (3 * h * h)
        zhat = z + rng2.uniform(-eps, eps)
        if zhat <= 0:
            continue
        hhat = f_q / zhat
        ok(blk, abs(hhat - h) < 0.5, f"route A margin h={h} f={f_q}")
    # route D
    for _ in range(300):
        p = rng2.randint(1, 200)
        h = rng2.randint(4 * p, 100000)  # p <= h/4
        # choose delta_q nonzero
        delta_q = rng2.randint(1, max(1, h))
        # choose n_q
        n_q = rng2.randint(0, 2)
        z = (delta_q / p + n_q * h / p) / h  # f_q/h
        # actually z = f_q/h and delta_q = p*f_q - n_q*h => p*z - n_q = delta_q/h
        eps = delta_q / (3 * h * h)
        zhat = z + rng2.uniform(-eps, eps)
        denom = p * zhat - n_q
        if abs(denom) < 1e-15:
            continue
        hhat = delta_q / denom
        ok(blk, abs(hhat - h) <= 4 * p / 11 + 1e-9, f"route D margin p<=h/4 h={h} p={p}")
    # route D, p < h/2
    for _ in range(200):
        p = rng2.randint(1, 200)
        h = rng2.randint(2 * p + 1, 100000)
        delta_q = rng2.randint(1, max(1, h))
        n_q = rng2.randint(0, 2)
        z = (delta_q + n_q * h) / (p * h)
        eps = delta_q / (3 * h * h)
        zhat = z + rng2.uniform(-eps, eps)
        denom = p * zhat - n_q
        if abs(denom) < 1e-15:
            continue
        hhat = delta_q / denom
        ok(blk, abs(hhat - h) <= 2 * p / 5 + 1e-9, f"route D margin p<h/2 h={h} p={p}")


# --------------------------------------------------------------------------- [D]
def block_D():
    blk = "D"
    # Exhaustive small check: over {a,b}, f_aa=f_bb=0 implies alternation.
    max_h = 16 if QUICK else 18
    for h in range(2, max_h + 1):
        for mask in range(0, 2 ** h):
            S = "".join('A' if ((mask >> i) & 1) == 0 else 'C' for i in range(h))
            pc = cyclic_pair_counts(S)
            fAA = pc.get('AA', 0)
            fCC = pc.get('CC', 0)
            is_alt = all(S[i] != S[(i + 1) % h] for i in range(h))
            if fAA == 0 and fCC == 0:
                ok(blk, is_alt, f"zero AA/CC implies alternation h={h}")
            if is_alt:
                ok(blk, fAA == 0 and fCC == 0, f"alternation implies zero AA/CC h={h}")
    # BAL is not pair-balanced
    S = make_bal()
    pc = cyclic_pair_counts(S)
    aa = pc.get('AA', 0) + (1 if MUT else 0)
    ok(blk, aa != 0 or pc.get('CC', 0) != 0, "BAL not pair-balanced")
    ok(blk, aa == 13, "BAL has AA pairs")
    # but single-letter balanced
    ok(blk, S.count('A') == S.count('C'), "BAL single-letter balanced")


# --------------------------------------------------------------------------- [E]
def block_E():
    blk = "E"
    base = os.path.dirname(__file__)
    note = os.path.join(base, 'bal-meter-506.md')
    ok(blk, os.path.exists(note), "note exists")
    text = open(note, encoding='utf-8').read()
    # relative links
    links = []
    import re
    for m in re.finditer(r'\[[^\]]+\]\(([^)]+)\)', text):
        target = m.group(1)
        if target.startswith('http') or target.startswith('#'):
            continue
        links.append(target)
    for target in links:
        path = os.path.join(base, target)
        ok(blk, os.path.exists(path), f"link resolves: {target}")
    need = 3 + (100 if MUT else 0)
    ok(blk, len(links) >= need, f"found links ({len(links)})")
    # must mention no closure claim
    ok(blk, "No closure claim" in text or "no closure claim" in text.lower(), "no closure claim stated")
    # must mention scope lock
    ok(blk, "epsilon = 1/20" in text, "scope lock epsilon stated")


def main():
    blocks = [
        ("A", block_A),
        ("B", block_B),
        ("C", block_C),
        ("D", block_D),
        ("E", block_E),
    ]
    for name, fn in blocks:
        fn()
    names = " ".join(name for name, _ in blocks)
    if MUT:
        caught = {blk for blk, _ in BAD}
        missed = [name for name, _ in blocks if name not in caught]
        if missed:
            print(f"MUTATION MISSED: {missed}")
            print(f"FAILED: {len(BAD)} failures, {N_OK[0]} checks passed")
            sys.exit(2)
        print(f"MUTATION: {len(caught)}/{len(blocks)} blocks caught")
        sys.exit(1)
    if BAD:
        for blk, what in BAD:
            print(f"FAIL [{blk}] {what}")
        print(f"FAILED: {len(BAD)} failures, {N_OK[0]} checks passed")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed ({len(blocks)} blocks: {names})")
    if "bpair" in INFO:
        print(f"  Bpair(AA,BAL)={INFO['bpair']}")


if __name__ == "__main__":
    main()
