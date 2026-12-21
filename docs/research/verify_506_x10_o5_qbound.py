#!/usr/bin/env python3
"""Exact verifier for x10-o5-qbound-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

The exact read-law / Aho-Corasick / modular-trace / F_J / CRT machinery is the
merged O5 verifier docs/research/verify_506_x10_o5_fs.py, imported here (as the
far2 and other O5 verifiers do); this script adds:

  [0] constants at L = 500: p_loc two ways, rigorous brackets for ln 2 and
      s = sqrt(ln 2/(2L)), c, z_need, and the exact identity
      1 - p_loc - z_need = (7/30 - s)/2 for both brackets of s;
  [A] exact toys against exhaustive enumeration of the literal read law
      (trace == brute force P_d, Psi_0 = P - 2Q - 1/10, the target
      equivalence, the far-singleton reduction), plus the exact algebra of the
      Q window and its collapse at P = 1/3 on a rational grid;
  [F] the F_J thresholds M(15,15) = 169, M(15,0) = M(0,15) = 292;
  [C] the exact located masses of the two L = 500 family words by CRT over
      primes in [1900000, 1999993] (a prime set disjoint from every O5 prime
      set on record: the recorded sets lie at most at 1000003 or at least at
      2398391), with the modulus bound, the per-word exactness bound
      n p^2 < 2^53, every origin in its a priori range, every residue
      re-checked, P[N = 0] + P[N = 1] <= 1, exact P, P_0, Psi_0, every margin,
      T_exact, Psi = Psi_0 + 2 T_exact, and the far-singleton identity;
  [D] the exact decisions: both words in RES' (structural), no RES''' member,
      B_139 above the gate with Q below (7/30 - s)/2 and Psi_0 > s, B_151 below
      the gate and below the margin line Psi_0 = s;
  [E] the note table and the O5 gap-map paragraph, pinned by exact parsing of
      the cells (never by substring), with real semantic mutations shown to be
      caught.

Standard library plus numpy; float64 is used only as an exact integer carrier
in the modular matrix products, under the per-word bound n p^2 < 2^53 checked
in [C].  No randomness.

Optional environment: O5_QB_CACHE=<dir> (development cache, off by default;
cached residues are re-validated by fresh spot residues before use),
O5_QB_CHUNK=<k> (stop the residue pass after k new primes per word so that an
interrupted run resumes), O5_QB_JOBS=<j> (residue workers, default 2, at most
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
L = 500
S_LO, _ = fs.sqrt_bracket(LN2_LO / (2 * L))
_, S_HI = fs.sqrt_bracket(LN2_HI / (2 * L))


def z_need(s):
    return (C_THR + s - Fr(1, 3)) / 2


Z_LO, Z_HI = z_need(S_LO), z_need(S_HI)

FAMILY = [
    ("B_139", "A" + "C" + "A" * 139 + "G" + "T" * (L - 142)),
    ("B_151", "A" + "C" + "A" * 151 + "G" + "T" * (L - 154)),
]
PRIME_TOP = 1999993
PRIME_FLOOR = 1900000
EXACT = {}


# ------------------------------------------------------------------ constants
def block_constants():
    check(P_LOC == fs.Q ** 16 * Fr(7, 4), "[0] p_loc definition")
    check(P_LOC == 16 * fs.Q ** 16 - 15 * fs.Q ** 17, "[0] p_loc two ways")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(LN2_LO < LN2_HI < Fr(693148, 10 ** 6), "[0] ln 2 brackets")
    check(S_LO ** 2 <= LN2_LO / (2 * L) and LN2_HI / (2 * L) <= S_HI ** 2,
          "[0] s(500) bracket")
    check(S_LO < S_HI, "[0] s(500) bracket ordered")
    check(S_HI < Fr(26328, 10 ** 6) and S_LO > Fr(26327, 10 ** 6),
          "[0] s(500) in (0.026327, 0.026328)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6),
          "[0] c = 0.559556...")
    for s in (S_LO, S_HI):
        check(1 - P_LOC - z_need(s) == (Fr(7, 30) - s) / 2,
              "[0] no-hit threshold identity 1 - p_loc - z_need = (7/30 - s)/2")
    check(Z_LO < Z_HI and Fr(126275, 10 ** 6) < Z_LO < Z_HI < Fr(126276, 10 ** 6),
          "[0] z_need = 0.126275... at L = 500")
    check(Fr(1019, 10 ** 4) < (Fr(7, 30) - S_HI) / 2,
          "[0] (7/30 - s)/2 > 0.1019")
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
        # implication Q <= (7/30 - s)/2 and P > 1/3  =>  Psi_0 > s
        if m["P"] > Fr(1, 3) and Qq <= (Fr(7, 30) - s_toy) / 2:
            check(m["psi0"] > s_toy, tag + " Q bound implies the target")
    # exact algebra on a rational grid: the Q window, its collapse, the form
    for P in (Fr(1, 3), Fr(1, 3) + Fr(1, 100), Fr(7, 20), Fr(3, 5)):
        for P0 in (Fr(1, 5), Fr(1, 4), Fr(3, 10)):
            if P0 > P:
                continue
            for s in (Fr(1, 50), Fr(29, 1000)):
                Q = P - P0
                psi0 = 2 * P0 - P - Fr(1, 10)
                check(psi0 == P - 2 * Q - Fr(1, 10), "[A] Q form on the grid")
                check((psi0 > s) == (Q < (P - Fr(1, 10) - s) / 2),
                      "[A] equivalence on the grid")
                if psi0 <= s and P > Fr(1, 3):
                    # Psi_0 <= s is Q >= (P-1/10-s)/2 (not <=): the <= direction
                    # is the target itself
                    check(Q >= (P - Fr(1, 10) - s) / 2,
                          "[A] Psi_0 <= s gives Q >= (P-1/10-s)/2")
                    check(Q > (Fr(7, 30) - s) / 2, "[A] box lower end")
                    check(((P - Fr(1, 10) - s) / 2 - (Fr(7, 30) - s) / 2
                           == (P - Fr(1, 3)) / 2), "[A] window width")
                if psi0 <= s and P == Fr(1, 3):
                    check(Q >= (Fr(7, 30) - s) / 2,
                          "[A] at the gate Q >= the common value")
                    check((Q > (Fr(7, 30) - s) / 2) == (psi0 < s),
                          "[A] at the gate Q above the common value iff Psi_0 < s")
    check((Fr(7, 30) - Fr(1, 50)) / 2 == (Fr(1, 3) - Fr(1, 10) - Fr(1, 50)) / 2,
          "[A] the window collapses at P = 1/3")


def block_fj():
    check(fs.Mval(15, 15) == 169, "[F] M(15,15) = 169")
    check(fs.Mval(15, 0) == 292 and fs.Mval(0, 15) == 292, "[F] M(15,0) = M(0,15) = 292")
    check(fs.Mval(1, 15) == 278, "[F] M(1,15) = 278")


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


def run_family():
    """The residue pass and the exact values; fills EXACT."""
    cache_dir = os.environ.get("O5_QB_CACHE")
    chunk = int(os.environ.get("O5_QB_CHUNK", "0"))
    jobs = min(2, max(1, int(os.environ.get("O5_QB_JOBS", "2"))))
    primes = my_primes(PRIME_TOP, 60 ** L)
    check(len(primes) == 142, "[C] exactly 142 primes")
    check(min(primes) == 1997939 and min(primes) > PRIME_FLOOR,
          "[C] smallest prime pinned at 1997939")
    check(max(primes) == PRIME_TOP, "[C] prime top pinned")
    # recorded O5 prime sets lie at most at 1000003 or at least at 2398391
    check(max(primes) < 2398391 and min(primes) > 1000003,
          "[C] disjoint from every recorded O5 prime set")
    prod = 1
    for p in primes:
        prod *= p
    check(prod > 60 ** L, "[C] prime product exceeds 60^500")
    check((60 ** L).bit_length() == 2954, "[C] 60^500 needs 2954 bits")
    check(prod.bit_length() == 2973, "[C] prime product is 2973 bits")
    check(len(set(primes)) == len(primes), "[C] primes distinct")
    check(all(fs.is_prime(p) for p in primes), "[C] primality of every prime")

    tasks = []
    for nm, S in FAMILY:
        wd = fs.Word(S)
        check(wd.L == L and fs.far_singleton(wd) is not None,
              "[C] %s is a far-singleton word of length L" % nm)
        check(len(wd.trans) == 166, "[C] %s has 166 AC states" % nm)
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
            wd = fs.Word(S)
            fast = fs.prep_fast(wd)
            for p in primes[:2]:
                if p in saved:
                    r, wp = fs.residues(wd, p, fast)
                    check(saved[p] == r + [wp],
                          "[C] %s cached residue at %d revalidated" % (nm, p))
    todo = [(nm, S, primes, saved, chunk) for nm, S, primes, saved, _ in tasks]
    results = {}
    if jobs == 2 and len(todo) == 2:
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
        # CRT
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
        check(len(runs) >= 5, "[B] %s has at least five cyclic runs" % nm)
        q = fs.far_singleton(wd)
        check(q is not None and min(q, L - q) == (140 if nm == "B_139" else 152),
              "[B] %s far singleton at the recorded distance" % nm)
        check(e["P"] > Fr(0) and e["P0"] > Fr(0), "[D] %s located masses positive" % nm)
        check(abs(e["psi0"] - (e["P"] - 2 * (e["P"] - e["P0"]) - Fr(1, 10)))
              == 0, "[D] %s Psi_0 = P - 2Q - 1/10" % nm)
        check(not (e["P"] > Fr(1, 3) and e["psi"] <= S_LO),
              "[D] %s is not a RES''' member" % nm)
    hi = EXACT["B_139"]
    lo = EXACT["B_151"]
    check(hi["P"] > Fr(1, 3), "[D] B_139 is above the gate")
    check(hi["psi0"] > S_HI, "[D] B_139 has Psi_0 > s")
    check(hi["P"] - hi["P0"] < (Fr(7, 30) - S_HI) / 2,
          "[D] B_139 has Q below (7/30 - s)/2")
    check(lo["P"] < Fr(1, 3), "[D] B_151 is below the gate")
    check(lo["psi0"] < S_LO, "[D] B_151 is below the margin line Psi_0 = s")
    check(hi["W"] > lo["W"], "[D] no-hit mass decreases along the family")


# ------------------------------------------------------------------ note pins
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-qbound-506.md")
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
        t = tok.strip(".;:()")
        if (t.count(".") == 1 and len(t.split(".")[1]) >= 4
                and t.replace(".", "").replace("+", "").replace("-", "").isdigit()):
            out.append(t)
    return out


def block_note():
    text = open(NOTE).read()
    rows = note_rows(text)
    for nm in ("B_139", "B_151"):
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
        check(dec_ok(cells[10], e["R"]), "[E] %s R cell exact" % nm)
    check(rows["B_139"][0][7] == "yes" and rows["B_151"][0][7] == "no",
          "[E] P > 1/3 cells")
    check(rows["B_139"][0][8] == "yes" and rows["B_151"][0][8] == "no",
          "[E] Psi_0 > s cells")
    check(rows["B_139"][0][9] == "no" and rows["B_151"][0][9] == "no",
          "[E] RES''' cells")
    # semantic mutations: a decision cell, a value cell and a label
    bad = mutate(text, "| `B_139` |", "| `B_140` |")
    check("B_139" not in note_rows(bad), "[E] M1 a row label mutation is caught")
    bad = mutate(text, "| yes | yes | no |", "| yes | no | no |")
    check(note_rows(bad)["B_139"][0][8] != "yes",
          "[E] M2 a Psi_0 > s decision mutation is caught")
    bad = mutate(text, "| no | no | no |", "| no | no | yes |")
    check(note_rows(bad)["B_151"][0][9] != "no",
          "[E] M3 a RES''' decision mutation is caught")
    bad = mutate(text, rows["B_139"][0][1], rows["B_139"][0][1][:-1]
                 + ("0" if rows["B_139"][0][1][-1] != "0" else "1"))
    check(not dec_ok(note_rows(bad)["B_139"][0][1], EXACT["B_139"]["P"]),
          "[E] M4 a one-digit P mutation is caught")
    # the gap-map paragraph of this packet
    gtext = open(GAPMAP).read()
    para = gap_para(gtext, "x10-o5-qbound-506.md")
    check(para is not None, "[E] gap map cites this note")
    if para is not None:
        decs = decimals(para)
        expected = [EXACT["B_139"]["P"], EXACT["B_139"]["P0"],
                    EXACT["B_139"]["P"] - EXACT["B_139"]["P0"],
                    EXACT["B_139"]["psi0"], EXACT["B_151"]["P"],
                    EXACT["B_151"]["psi0"]]
        check(len(decs) == len(expected),
              "[E] gap-map paragraph has exactly the six pinned decimals")
        for tok, ex in zip(decs, expected):
            check(dec_ok(tok, ex), "[E] gap-map decimal %s pinned" % tok)
        check(para.count("stays **OPEN**") == 2,
              "[E] gap-map paragraph has both OPEN labels")
        bad_para = mutate(para, "stays **OPEN**", "stays **CLOSED**")
        bad = mutate(gtext, para, bad_para)
        check(gap_para(bad, "x10-o5-qbound-506.md").count("stays **OPEN**") != 2,
              "[E] M5 a gap-map OPEN label mutation is caught")
        bad_para = mutate(para, decs[0],
                          decs[0][:-1] + ("0" if decs[0][-1] != "0" else "1"))
        bad = mutate(gtext, para, bad_para)
        check(decimals(gap_para(bad, "x10-o5-qbound-506.md"))[0] != decs[0],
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
    print("%d checks, %d failed" % (fs.CHECKS, len(fs.FAILS)))
    print("OK" if not fs.FAILS else "FAILED")
    return 0 if not fs.FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
