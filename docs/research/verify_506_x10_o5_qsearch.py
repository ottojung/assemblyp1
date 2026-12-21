#!/usr/bin/env python3
"""Exact verifier for x10-o5-qsearch-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

The exact read-law / Aho-Corasick / modular-trace / F_J / CRT machinery is the
merged O5 verifier docs/research/verify_506_x10_o5_fs.py, imported here (as the
far2, qbound and other O5 verifiers do); this script adds:

  [0] constants at L = 400: p_loc two ways, rigorous brackets for ln 2 and
      s = sqrt(ln 2/(2L)), c, z_need, the exact no-hit threshold identity
      1 - p_loc - z_need = (7/30 - s)/2 for both brackets of s, and the
      gate constant (7/30 - s)/2 in (0.101949, 0.101950);
  [A] exact toys against exhaustive enumeration of the literal read law
      (trace == brute force P_d, Psi_0 = P - 2Q - 1/10, the target
      equivalence, the far-singleton reduction) and the exact algebra of the
      Q-at-gate criterion on a rational grid (Q > (7/30 - s)/2 is necessary
      for a RES''' member; Q <= (7/30 - s)/2 at P > 1/3 implies Psi_0 > s;
      the P_0 bound at the gate);
  [F] the F_J thresholds M(15,15) = 169, M(15,0) = M(0,15) = 292,
      M(1,15) = 278, M(2,15) = 265;
  [B] the structural RES' facts of every family word (SING, c*, primitivity,
      outside H^(16), exact cyclic runs, far singleton at the recorded
      distance, exact R > 3/8, ARC fails, SPLITF/SPLITCLEAN premises empty);
  [C] the exact located masses by CRT over 113 primes in [2098351, 2099963]
      (a prime set disjoint from every O5 prime set whose range is on record:
      the recorded sets lie at most at 1999993 or at least at 2398391, or
      descend from 999983 in the short-word block), with the modulus bound,
      the per-word exactness bound n p^2 < 2^53, every origin in its a priori
      range, every residue re-checked, P[N = 0] + P[N = 1] <= 1, exact P,
      P_0, Q, Psi_0, every margin, T_exact, Psi = Psi_0 + 2 T_exact, and the
      far-singleton identity;
  [D] the exact decisions: all three words in RES' (structural), no RES'''
      member, every word above the gate with Psi_0 > s, every Q below
      (7/30 - s)/2 with a margin > 0.004, the exact maximum Q of the family at
      Y105, and the imported exact controls (the audited words of the merged
      record) all with Q below their gate constant;
  [E] the note table and the O5 gap-map paragraph, pinned by exact parsing of
      the cells (never by substring), with real semantic mutations shown to be
      caught.

Standard library plus numpy; float64 is used only as an exact integer carrier
in the modular matrix products, under the per-word bound n p^2 < 2^53 checked
in [C].  No randomness.

Optional environment: O5_QS_CACHE=<dir> (development cache, off by default;
cached residues are re-validated by fresh spot residues before use),
O5_QS_CHUNK=<k> (stop the residue pass after k new primes per word so that an
interrupted run resumes), O5_QS_JOBS=<j> (residue workers, default 2, at most
2 by the project resource rule), and --compute-only (stop before the note
pins).
"""

import os
import sys
import json
import importlib.util
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))

# ------------------------------------------------------- merged exact machinery
_spec = importlib.util.spec_from_file_location(
    "verify_506_x10_o5_fs", os.path.join(HERE, "verify_506_x10_o5_fs.py"))
fs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fs)

check = fs.check
ALPH = fs.ALPH
LN2_LO, LN2_HI = fs.LN2_LO, fs.LN2_HI
P_LOC = fs.P_LOC
C_THR = fs.C_THR

# --------------------------------------------------------------- this packet
L = 400
S_LO, _ = fs.sqrt_bracket(LN2_LO / (2 * L))
_, S_HI = fs.sqrt_bracket(LN2_HI / (2 * L))
GATE_LO = (Fr(7, 30) - S_HI) / 2   # <= (7/30 - s)/2
GATE_HI = (Fr(7, 30) - S_LO) / 2   # >= (7/30 - s)/2


def z_need(s):
    return (C_THR + s - Fr(1, 3)) / 2


Z_LO, Z_HI = z_need(S_LO), z_need(S_HI)

FAMILY = [
    ("Y105", "A" * 2 + "C" + "A" * 105 + "G" + "T" * 291),
    ("Y110", "A" * 2 + "C" + "A" * 110 + "G" + "T" * 286),
    ("Y120", "A" * 2 + "C" + "A" * 120 + "G" + "T" * 276),
]
FAR_DIST = {"Y105": 106, "Y110": 111, "Y120": 121}
PRIME_TOP = 2099999
PRIME_FLOOR = 2000000
EXACT = {}

# imported exact controls from the audited merged record: (name, P, P_0,
# Psi_0, L) at their printed precision (the decisions use the exact values
# computed in [C] for the new words; the controls are consistency pins).
CONTROLS = [
    ("F1_139", Fr("0.337649816806154"), Fr("0.243783612145615"), Fr("0.049917407485076"), 400),
    ("F1_140", Fr("0.335228692430462"), Fr("0.241562960123128"), Fr("0.047897227815795"), 400),
    ("F1_141", Fr("0.332823659837399"), Fr("0.239362536266766"), Fr("0.045901412696133"), 400),
    ("W_hi", Fr("0.382081604771662"), Fr("0.285308776230073"), Fr("0.088535947688484"), 400),
    ("W_lo", Fr("0.303814505127024"), Fr("0.213282980106512"), Fr("0.022751455086000"), 400),
    ("X6080", Fr("0.410281486946032"), Fr("0.313971852066425"), Fr("0.117662000000000"), 400),
    ("B_139", Fr("0.333930279088679"), Fr("0.240493682408931"), Fr("0.047057085729183"), 500),
    ("B_151", Fr("0.306209681913897"), Fr("0.215483337656947"), Fr("0.024756993399997"), 500),
]


def gate_lo_at(Lx):
    """A lower bound of (7/30 - s(Lx))/2 (s at its upper bracket)."""
    if Lx == L:
        return GATE_LO
    _, shi = fs.sqrt_bracket(LN2_HI / (2 * Lx))
    return (Fr(7, 30) - shi) / 2


# ------------------------------------------------------------------ constants
def block_constants():
    check(P_LOC == fs.Q ** 16 * Fr(7, 4), "[0] p_loc definition")
    check(P_LOC == 16 * fs.Q ** 16 - 15 * fs.Q ** 17, "[0] p_loc two ways")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(LN2_LO < LN2_HI < Fr(693148, 10 ** 6), "[0] ln 2 brackets")
    check(S_LO ** 2 <= LN2_LO / (2 * L) and LN2_HI / (2 * L) <= S_HI ** 2,
          "[0] s(400) bracket")
    check(S_LO < S_HI, "[0] s(400) bracket ordered")
    check(S_HI < Fr(29436, 10 ** 6) and S_LO > Fr(29435, 10 ** 6),
          "[0] s(400) in (0.029435, 0.029436)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6),
          "[0] c = 0.559556...")
    for s in (S_LO, S_HI):
        check(1 - P_LOC - z_need(s) == (Fr(7, 30) - s) / 2,
              "[0] no-hit threshold identity 1 - p_loc - z_need = (7/30 - s)/2")
    check(Z_LO < Z_HI and Fr(127829, 10 ** 6) < Z_LO < Z_HI < Fr(127830, 10 ** 6),
          "[0] z_need = 0.127829... at L = 400")
    check(Fr(101949, 10 ** 6) < GATE_LO < GATE_HI < Fr(101950, 10 ** 6),
          "[0] gate constant (7/30 - s)/2 in (0.101949, 0.101950)")
    check(GATE_LO > Fr(1, 10), "[0] the gate constant exceeds 1/10")
    for nm, S in FAMILY:
        check(len(S) == L, "[0] %s has length L" % nm)


# ----------------------------------------------------------------- exact toys
def block_toys():
    for S, w in (("AACGA", 2), ("AACGAA", 2), ("AACGTAC", 2), ("AACGTACG", 3)):
        wd = fs.Word(S, w)
        D, Wtr, den, _ = fs.toy_trace(wd)
        Pd_tr = {o: Fr(D[o], den) for o in range(wd.L) if D[o]}
        Pd, f, J, _ = fs.toy_brute(wd)
        tag = "[A] toy %s w=%d" % (S, w)
        check(Pd_tr == Pd, tag + " trace == brute force P_d")
        m = fs.toy_margins(wd, Pd)
        s_toy = Fr(1, 50)
        Qq = m["P"] - m["P0"]
        check(m["psi0"] == m["P"] - 2 * Qq - Fr(1, 10), tag + " Psi_0 = P - 2Q - 1/10")
        check((m["psi0"] > s_toy) == (Qq < (m["P"] - Fr(1, 10) - s_toy) / 2),
              tag + " target equivalence")
        check(Qq >= 0 and m["P0"] >= 0, tag + " located masses nonnegative")
        if fs.far_singleton(wd) is not None:
            check(m["T"] == 0 and m["psi"] == m["psi0"],
                  tag + " far singleton: T_exact = 0, Psi = Psi_0")
        if m["P"] > Fr(1, 3) and Qq <= (Fr(7, 30) - s_toy) / 2:
            check(m["psi0"] > s_toy, tag + " Q bound implies the target")
    # exact algebra on a rational grid: the Q-at-gate criterion
    for P in (Fr(1, 3), Fr(1, 3) + Fr(1, 100), Fr(7, 20), Fr(3, 5)):
        for P0 in (Fr(1, 5), Fr(1, 4), Fr(3, 10), Fr(1, 2)):
            if P0 > P:
                continue
            for s in (Fr(1, 50), Fr(29, 1000)):
                Q = P - P0
                psi0 = 2 * P0 - P - Fr(1, 10)
                check(psi0 == P - 2 * Q - Fr(1, 10), "[A] Q form on the grid")
                check((psi0 > s) == (Q < (P - Fr(1, 10) - s) / 2),
                      "[A] equivalence on the grid")
                if psi0 <= s and P > Fr(1, 3):
                    # a would-be RES''' member: Q is ABOVE both ends
                    check(Q >= (P - Fr(1, 10) - s) / 2,
                          "[A] Psi_0 <= s gives Q >= (P-1/10-s)/2")
                    check(Q > (Fr(7, 30) - s) / 2, "[A] box lower end")
                    check(((P - Fr(1, 10) - s) / 2 - (Fr(7, 30) - s) / 2
                           == (P - Fr(1, 3)) / 2), "[A] window width")
                if P > Fr(1, 3) and Q <= (Fr(7, 30) - s) / 2:
                    check(psi0 > s, "[A] Q <= gate at P > 1/3 implies Psi_0 > s")
                if Q > (Fr(7, 30) - s) / 2 and P > Fr(1, 3):
                    check(P0 < P - (Fr(7, 30) - s) / 2,
                          "[A] Q > gate forces P_0 below the line")
                if P == Fr(1, 3) and Q > (Fr(7, 30) - s) / 2:
                    check(psi0 < s, "[A] at the gate Q > gate means Psi_0 < s")
    # the gate constant is the P = 1/3 collapse of the target window
    check((Fr(7, 30) - Fr(1, 50)) / 2 == (Fr(1, 3) - Fr(1, 10) - Fr(1, 50)) / 2,
          "[A] the window collapses at P = 1/3")


def block_fj():
    check(fs.Mval(15, 15) == 169, "[F] M(15,15) = 169")
    check(fs.Mval(15, 0) == 292 and fs.Mval(0, 15) == 292, "[F] M(15,0) = M(0,15) = 292")
    check(fs.Mval(1, 15) == 278, "[F] M(1,15) = 278")
    check(fs.Mval(2, 15) == 265, "[F] M(2,15) = 265")


# -------------------------------------------------------------- prime set
def my_primes(top, bound):
    ps = []
    prod = 1
    nn = top
    while prod <= bound:
        if nn < PRIME_FLOOR:
            raise RuntimeError("prime range exhausted")
        if fs.is_prime(nn):
            ps.append(nn)
            prod *= nn
        nn -= 2
        if nn % 2 == 0:
            nn -= 1
    return ps


# ------------------------------------------------------------- residue pass
def _worker(job):
    nm, S, primes, saved, limit = job
    wd = fs.Word(S)
    fast = fs.prep_fast(wd)
    out = dict(saved)
    done = 0
    for p in primes:
        if p in out:
            continue
        r, wp = fs.residues(wd, p, fast)
        out[p] = r + [wp]
        done += 1
        if limit and done >= limit:
            break
    return nm, out


CACHE_USED = [False]


def run_family():
    """The residue pass and the exact values; fills EXACT."""
    cache_dir = os.environ.get("O5_QS_CACHE")
    chunk = int(os.environ.get("O5_QS_CHUNK", "0"))
    jobs = min(2, max(1, int(os.environ.get("O5_QS_JOBS", "2"))))
    primes = my_primes(PRIME_TOP, 60 ** L)
    check(len(primes) == 113, "[C] exactly 113 primes")
    check(min(primes) == 2098351 and min(primes) > PRIME_FLOOR,
          "[C] smallest prime pinned at 2098351")
    check(max(primes) == 2099963, "[C] largest prime pinned at 2099963")
    # recorded O5 prime sets lie at most at 1999993 or at least at 2398391
    # (the res4 audit's short-word block descends from 999983)
    check(max(primes) < 2398391 and min(primes) > 1999993,
          "[C] disjoint from every recorded O5 prime set range")
    prod = 1
    for p in primes:
        prod *= p
    check(prod > 60 ** L, "[C] prime product exceeds 60^400")
    check((60 ** L).bit_length() == 2363, "[C] 60^400 needs 2363 bits")
    check(prod.bit_length() == 2374, "[C] prime product is 2374 bits")
    check(len(set(primes)) == len(primes), "[C] primes distinct")
    check(all(fs.is_prime(p) for p in primes), "[C] primality of every prime")

    tasks = []
    for nm, S in FAMILY:
        wd = fs.Word(S)
        check(wd.L == L and fs.far_singleton(wd) is not None,
              "[C] %s is a far-singleton word of length L" % nm)
        check(len(wd.trans) == 178, "[C] %s has 178 AC states" % nm)
        check(len(wd.trans) * max(primes) ** 2 < 2 ** 53,
              "[C] %s exactness bound n p^2 < 2^53" % nm)
        check(60 ** L < prod, "[C] %s modulus bound" % nm)
        saved = {}
        path = None
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)
            path = os.path.join(cache_dir, nm + ".json")
            if os.path.exists(path):
                saved = {int(k): v for k, v in json.load(open(path)).items()}
        tasks.append((nm, S, primes, saved, path))
    # fresh spot re-validation of cached residues
    for nm, S, primes, saved, path in tasks:
        if saved:
            CACHE_USED[0] = True
            wd = fs.Word(S)
            fast = fs.prep_fast(wd)
            for p in primes[:2]:
                if p in saved:
                    r, wp = fs.residues(wd, p, fast)
                    check(saved[p] == r + [wp],
                          "[C] %s cached residue at %d revalidated" % (nm, p))
    todo = [(nm, S, primes, saved, chunk) for nm, S, primes, saved, _ in tasks]
    results = {}
    if jobs == 2 and len(todo) == 3:
        import concurrent.futures
        with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
            for nm, out in ex.map(_worker, todo):
                results[nm] = out
    else:
        for job in todo:
            nm, out = _worker(job)
            results[nm] = out
    incomplete = False
    for nm, S, primes, saved, path in tasks:
        out = results[nm]
        if path:
            tmp = path + ".tmp"
            json.dump({str(k): v for k, v in out.items()}, open(tmp, "w"))
            os.replace(tmp, path)
        if any(p not in out for p in primes):
            incomplete = True
    if incomplete:
        return False
    for nm, S, primes, saved, path in tasks:
        out = results[nm]
        rs = [out[p] for p in primes]
        Wex, _ = fs.crt([v[-1] for v in rs], primes, 60 ** L)
        wd = fs.Word(S)
        Pd = {}
        for o in range(L):
            x, _ = fs.crt([row[o] for row in rs], primes, 60 ** L)
            check(x < 60 ** L, "[C] %s origin %d in a priori range" % (nm, o))
            check(all(x % p == row[o] for row, p in zip(rs, primes)),
                  "[C] %s origin %d residue re-check" % (nm, o))
            if x:
                Pd[o] = Fr(x, 60 ** L)
        check(all(Wex % p == row[-1] for row, p in zip(rs, primes)),
              "[C] %s no-hit residue re-check" % nm)
        check(Wex < 60 ** L, "[C] %s no-hit trace in range" % nm)
        check(len(Pd) <= L, "[C] %s at most L nonzero origin masses" % nm)
        m = fs.toy_margins(wd, Pd)
        Wv = Fr(Wex, 60 ** L)
        check(m["P"] + Wv <= 1, "[C] %s P[N=1] + P[N=0] <= 1" % nm)
        check(all(m["M"][r] == m["psi0"] + 2 * m["G"][r] for r in m["M"]),
              "[C] %s margin identity" % nm)
        check(m["T"] == 0 and m["psi"] == m["psi0"],
              "[C] %s far singleton: T_exact = 0, Psi = Psi_0" % nm)
        EXACT[nm] = dict(wd=wd, Pd=Pd, **m, W=Wv)
    return True


# ---------------------------------------------------------------- decisions
def block_decisions():
    for nm, S in FAMILY:
        e = EXACT[nm]
        wd = e["wd"]
        runs, R = fs.structural(wd, "[B] %s" % nm, full=True)
        e["R"] = R
        q = fs.far_singleton(wd)
        check(q is not None and min(q, L - q) == FAR_DIST[nm],
              "[B] %s far singleton at the recorded distance" % nm)
        check(e["P"] > Fr(1, 3), "[D] %s is above the gate" % nm)
        check(e["psi0"] > S_HI, "[D] %s has Psi_0 > s" % nm)
        Q = e["P"] - e["P0"]
        check(Q == e["P"] - e["P0"], "[D] %s Q = P - P_0" % nm)
        check(Q < GATE_LO, "[D] %s has Q below (7/30 - s)/2" % nm)
        check(GATE_LO - Q > Fr(4, 1000),
              "[D] %s Q is below the gate by more than 0.004" % nm)
        check(not (e["P"] > Fr(1, 3) and e["psi"] <= S_LO),
              "[D] %s is not a RES''' member" % nm)
    qs = {nm: EXACT[nm]["P"] - EXACT[nm]["P0"] for nm, _ in FAMILY}
    check(qs["Y105"] > qs["Y110"] > qs["Y120"],
          "[D] the exact Q is strictly ordered Y105 > Y110 > Y120")
    # imported exact controls of the merged record, in their repaired forms
    for nm, P, P0, psi0, Lx in CONTROLS:
        Q = P - P0
        check(Q < gate_lo_at(Lx), "[D] control %s has Q below its gate constant" % nm)
        if P > Fr(1, 3):
            check(Q < GATE_LO, "[D] control %s (above gate) has Q below the L=400 gate" % nm)
    check(dec_ok("0.382081604771662", EXACT["Y120"]["P"]),
          "[D] Y120 reproduces the audited W_hi P")
    check(dec_ok("0.285308776230073", EXACT["Y120"]["P0"]),
          "[D] Y120 reproduces the audited W_hi P_0")
    check(dec_ok("0.088535947688484", EXACT["Y120"]["psi0"]),
          "[D] Y120 reproduces the audited W_hi Psi_0")


# ------------------------------------------------------------------ note pins
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-qsearch-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")


def dec_ok(cell, exact):
    """The cell is the exact value rounded at its printed precision."""
    tok = cell.strip().strip("`").lstrip("+")
    if "." not in tok:
        return False
    ip, fp = tok.split(".")
    k = len(fp)
    return Fr(int(ip + fp), 10 ** k) == Fr(round(exact * 10 ** k), 10 ** k)


def note_rows(text):
    rows = {}
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2:
            continue
        key = cells[0].strip().strip("`")
        if key == "word":
            continue
        rows.setdefault(key, []).append(cells)
    return rows


def mutate(text, old, new):
    assert text.count(old) >= 1, "mutation target absent: %r" % old
    return text.replace(old, new, 1)


def gap_para(text, marker):
    idx = text.find(marker)
    if idx < 0:
        return None
    end = text.find("\n\n", idx)
    return text[idx:] if end < 0 else text[idx:end]


def decimals(para):
    out = []
    for tok in para.replace("`", " ").replace(",", " ").split():
        t = tok.strip(".;:(),")
        if (t.count(".") == 1 and len(t.split(".")[1]) >= 4
                and t.replace(".", "").replace("+", "").replace("-", "").isdigit()):
            out.append(t)
    return out


def block_note():
    text = open(NOTE).read()
    rows = note_rows(text)
    for nm, _ in FAMILY:
        e = EXACT[nm]
        check(nm in rows, "[E] note has the %s row" % nm)
        if nm not in rows:
            continue
        cells = rows[nm][0]
        check(dec_ok(cells[1], e["P"]), "[E] %s P cell exact" % nm)
        check(dec_ok(cells[2], e["P0"]), "[E] %s P_0 cell exact" % nm)
        check(dec_ok(cells[3], e["P"] - e["P0"]), "[E] %s Q cell exact" % nm)
        check(dec_ok(cells[4], e["psi0"]), "[E] %s Psi_0 cell exact" % nm)
        check(dec_ok(cells[5], e["T"]), "[E] %s T_exact cell exact" % nm)
        check(dec_ok(cells[6], e["W"]), "[E] %s P[N=0] cell exact" % nm)
        check(cells[7] == "yes", "[E] %s P > 1/3 cell" % nm)
        check(cells[8] == "yes", "[E] %s Q < (7/30 - s)/2 cell" % nm)
        check(cells[9] == "no", "[E] %s RES''' cell" % nm)
    # semantic mutations: a row label, a Q value, a decision cell
    def row_line(txt, nm):
        return next(ln for ln in txt.splitlines() if ln.startswith("| `%s` |" % nm))

    bad = mutate(text, "| `Y105` |", "| `Y106` |")
    check("Y105" not in note_rows(bad), "[E] M1 a row label mutation is caught")
    line = row_line(text, "Y105")
    bad = mutate(text, line, line.replace("| yes | yes | no |", "| yes | no | no |", 1))
    check(note_rows(bad)["Y105"][0][8] != "yes",
          "[E] M2 a Q-bound decision mutation is caught")
    line = row_line(text, "Y110")
    bad = mutate(text, line, line[:-4] + "yes |")
    check(note_rows(bad)["Y110"][0][9] != "no",
          "[E] M3 a RES''' decision mutation is caught")
    cell = rows["Y105"][0][3]
    line = row_line(text, "Y105")
    bad = mutate(text, line, line.replace(cell, cell[:-1] + ("0" if cell[-1] != "0" else "1"), 1))
    check(not dec_ok(note_rows(bad)["Y105"][0][3], EXACT["Y105"]["P"] - EXACT["Y105"]["P0"]),
          "[E] M4 a one-digit Q mutation is caught")
    # the gap-map paragraph of this packet
    gtext = open(GAPMAP).read()
    para = gap_para(gtext, "x10-o5-qsearch-506.md")
    check(para is not None, "[E] gap map cites this note")
    if para is not None:
        decs = decimals(para)
        expected = [EXACT["Y105"]["P"] - EXACT["Y105"]["P0"],
                    EXACT["Y110"]["P"] - EXACT["Y110"]["P0"],
                    EXACT["Y120"]["P"] - EXACT["Y120"]["P0"]]
        check(len(decs) == len(expected),
              "[E] gap-map paragraph has exactly the three pinned decimals")
        for tok, ex in zip(decs, expected):
            check(dec_ok(tok, ex), "[E] gap-map decimal %s pinned" % tok)
        check(para.count("stays **OPEN**") == 2,
              "[E] gap-map paragraph has both OPEN labels")
        bad_para = mutate(para, "stays **OPEN**", "stays **CLOSED**")
        bad = mutate(gtext, para, bad_para)
        check(gap_para(bad, "x10-o5-qsearch-506.md").count("stays **OPEN**") != 2,
              "[E] M5 a gap-map OPEN label mutation is caught")
        bad_para = mutate(para, decs[0],
                          decs[0][:-1] + ("0" if decs[0][-1] != "0" else "1"))
        bad = mutate(gtext, para, bad_para)
        check(decimals(gap_para(bad, "x10-o5-qsearch-506.md"))[0] != decs[0],
              "[E] M6 a gap-map decimal mutation is caught")


def main():
    compute_only = "--compute-only" in sys.argv
    block_constants()
    block_toys()
    block_fj()
    ok = run_family()
    if not ok:
        print("%d checks, %d failed" % (fs.CHECKS, len(fs.FAILS)))
        print("INCOMPLETE (residue pass stopped early; rerun to continue)")
        return 2
    block_decisions()
    if not compute_only:
        block_note()
    # assert the total check count: 2692 with a full cache (6 spot
    # revalidations), 2686 cold (the same run without them)
    expected = 2692 if CACHE_USED[0] else 2686
    if fs.CHECKS != expected:
        fs.FAILS.append("[all] total check count %d != %d" % (fs.CHECKS, expected))
    print("%d checks, %d failed" % (fs.CHECKS, len(fs.FAILS)))
    print("OK" if not fs.FAILS else "FAILED")
    return 0 if not fs.FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
