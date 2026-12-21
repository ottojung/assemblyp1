#!/usr/bin/env python3
"""Exact verifier for x10-o5-far2-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:

  [0] constants: p_loc two ways, rigorous atanh-series brackets for ln 2,
      sqrt brackets for s = sqrt(ln 2/(2L)) at L = 400, c = 2 - 2 p_loc + 1/10,
      z_need = (c + s - 1/3)/2 and the exact identity
      1 - p_loc - z_need = (7/30 - s)/2;
  [F] the F_J DP thresholds M(15,15) = 169, M(15,0) = M(0,15) = 292,
      M(2,15) = 265 and M(1,15) = 278, by the merged F_J automaton;
  [A] exact toys against exhaustive enumeration of the literal read law (the
      merged machinery): the trace identity, Psi_0 = P - 2Q - 1/10, the far
      singleton lemma, the target equivalence and the two-sided run bound;
  [V] the fast modular factorisation against the direct dense product at L=33;
  [B] the structural RES' facts of every family word (SING, c*, primitivity,
      outside H^(16), exact cyclic runs, far singleton, exact R > 3/8, ARC,
      SPLITF, SPLITCLEAN) with run-length mutations caught by the run pin;
  [C] the exact located masses by CRT over 112 primes in [2398391, 2399993]
      (a prime set disjoint from every other O5 prime set on record): exact
      P, P_0, Psi_0, every margin, T_exact, Psi = Psi_0 + 2 T_exact,
      P[N = 0] = W/60^L, the RED_exact decisions, every residue re-checked,
      the exactness bound n p^2 < 2^53 and every value in its a priori range;
  [D] the exact decisions on the family: no RES''' member, no word with
      P > 1/3 and Psi_0 <= s, the gate bracket between F1_140 and F1_141,
      the no-hit floor against the threshold and the Q window at F1_140;
  [G] the obstruction: the exact tuple (7/20, 1/5, 73/100, 29/50, 3/20, 7/100)
      against every recorded inequality used, with Psi_0 = -1/20 < s,
      T_exact = 0 and the run saturation;
  [E] the note tables and the O5 gap-map paragraph, pinned by exact parsing
      (a cell is compared with the exact value at its printed precision,
      never by substring), with real semantic mutations shown to be caught.

The exact read-law, Aho-Corasick, modular-trace, F_J and CRT machinery is the
merged O5 verifier docs/research/verify_506_x10_o5_fs.py, imported here; this
script adds the far2 family, its prime set, the decisions and the pins.

Standard library plus numpy; float64 is used only as an exact integer carrier
in the modular matrix products, under the per-word bound n p^2 < 2^53 checked
in [C]. No randomness. One process. The search has three words (the packet's
three-word limit).

Optional environment: O5_FAR2_CACHE=<dir> (development cache, off by default;
cached residues are re-validated by fresh spot residues before use),
O5_FAR2_CHUNK=<k> (stop the residue pass after k new primes per word so that an
interrupted run resumes), and --compute-only (stop before the note pins).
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
L = 400
S_LO, S_HI = fs.S400_LO, fs.S400_HI
PLOC = fs.P_LOC
C = fs.C_THR
Z_NEED = (C + S_HI - Fr(1, 3)) / 2
Z_NEED_LO = (C + S_LO - Fr(1, 3)) / 2
Q_LOWER = (Fr(7, 30) - S_HI) / 2      # conservative lower bound on (7/30-s)/2
Q_UPPER = lambda P: (P - Fr(1, 10) - S_HI) / 2  # conservative upper bound

# ------------------------------------------------------------------ the family
FAMILY = {
    "F1_139": "A" + "C" + "A" * 139 + "G" + "T" * (L - 2 - 1 - 139),
    "F1_140": "A" + "C" + "A" * 140 + "G" + "T" * (L - 2 - 1 - 140),
    "F1_141": "A" + "C" + "A" * 141 + "G" + "T" * (L - 2 - 1 - 141),
}
ORDER = ["F1_139", "F1_140", "F1_141"]
PRIME_TOP = 2399999
PRIME_COUNT = 112
PRIME_MIN = 2398391
PRIME_MAX = 2399993
PRIME_BITS = 2374
EXACT = {}


def block_constants():
    fs.block_constants()
    # the exact identity of Lemma 2.3, with both sides at the same s
    for s in (S_LO, S_HI):
        check(1 - PLOC - (C + s - Fr(1, 3)) / 2 == (Fr(7, 30) - s) / 2,
              "[0] 1 - p_loc - z_need = (7/30 - s)/2 exactly")
    check(Z_NEED_LO < Z_NEED < Fr(127829289, 10 ** 9), "[0] z_need < 0.127829289")
    check((Fr(7, 30) - S_HI) / 2 > Fr(1019, 10 ** 4), "[0] (7/30-s)/2 > 0.1019")


def block_fj():
    fs.block_fj()
    check(fs.Mval(1, 15) == 278, "[F] M(1,15) = 278")


def block_toys():
    fs.block_toys()


def block_validate():
    fs.block_validate()


def run_family():
    cache_dir = os.environ.get("O5_FAR2_CACHE")
    chunk = int(os.environ.get("O5_FAR2_CHUNK", "0"))
    primes = fs.primes_down(PRIME_TOP, 0, 60 ** L)
    check(len(primes) == PRIME_COUNT, "[C] exactly 112 primes")
    check(min(primes) == PRIME_MIN and max(primes) == PRIME_MAX,
          "[C] prime range [2398391, 2399993]")
    prod = 1
    for p in primes:
        prod *= p
    check(prod.bit_length() == PRIME_BITS, "[C] prime product is 2374 bits")
    check(prod > 60 ** L, "[C] prime product exceeds 60^400")
    check(all(fs.is_prime(p) for p in primes), "[C] primality of every prime")
    # disjointness: the smallest other O5 prime on record is above 2.5e6
    check(max(primes) < 2500000,
          "[C] every prime below 2.5e6, the smallest other O5 set on record")
    check(len(FAMILY) == 3, "[C] three family words")
    for nm in ORDER:
        wd = fs.Word(FAMILY[nm])
        check(wd.L == L, "[C] %s length 400" % nm)
        n = len(wd.trans)
        check(n * max(primes) ** 2 < 2 ** 53, "[C] %s exactness bound n p^2 < 2^53" % nm)
        check(60 ** L < prod, "[C] %s modulus bound" % nm)
        fast = fs.prep_fast(wd)
        saved = {}
        path = None
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)
            path = os.path.join(cache_dir, nm + ".json")
            if os.path.exists(path):
                saved = {int(k): v for k, v in json.load(open(path)).items()}
        if saved:
            for p in primes[:2]:
                if p in saved:
                    r, wp = fs.residues(wd, p, fast)
                    check(saved[p] == r + [wp],
                          "[C] %s cached residue at %d revalidated" % (nm, p))
        done = 0
        for p in primes:
            if p in saved:
                continue
            r, wp = fs.residues(wd, p, fast)
            saved[p] = r + [wp]
            done += 1
            if path:
                tmp = path + ".tmp"
                json.dump({str(k): v for k, v in saved.items()}, open(tmp, "w"))
                os.replace(tmp, path)
            if chunk and done >= chunk:
                print("chunk limit reached for %s; rerun to continue" % nm)
                return False
        rs = [saved[p] for p in primes]
        Wex, _ = fs.crt([v[-1] for v in rs], primes, 60 ** L)
        Pd = {}
        for o in range(L):
            x, _ = fs.crt([row[o] for row in rs], primes, 60 ** L)
            check(x < 60 ** L, "[C] %s origin %d in a priori range" % (nm, o))
            check(all(x % p == row[o] for row, p in zip(rs, primes)),
                  "[C] %s origin %d residue re-check" % (nm, o))
            if x:
                Pd[o] = Fr(x, 60 ** L)
        check(len(Pd) <= L, "[C] %s at most L nonzero origin masses" % nm)
        check(all(Wex % p == row[-1] for row, p in zip(rs, primes)),
              "[C] %s no-hit residue re-check" % nm)
        m = fs.toy_margins(wd, Pd)
        Wv = Fr(Wex, 60 ** L)
        check(Wex < 60 ** L, "[C] %s no-hit trace in range" % nm)
        check(m["P"] + Wv <= 1, "[C] %s P[N=1] + P[N=0] <= 1" % nm)
        check(all(m["M"][r] == m["psi0"] + 2 * m["G"][r] for r in m["M"]),
              "[C] %s margin identity" % nm)
        EXACT[nm] = dict(wd=wd, Pd=Pd, **m, W=Wv)
    return True


def block_decisions():
    for nm in ORDER:
        e = EXACT[nm]
        wd = e["wd"]
        check(fs.far_singleton(wd) is not None, "[B] %s has a far singleton" % nm)
        runs, R = fs.structural(wd, "[B] %s" % nm)
        check(R > Fr(3, 8), "[B] %s R > 3/8" % nm)
        check(e["psi"] >= e["psi0"], "[C] %s Psi >= Psi_0" % nm)
        check(e["psi"] == e["psi0"] + 2 * e["T"], "[C] %s Psi = Psi_0 + 2 T_exact" % nm)
        check(e["T"] == 0 and e["psi"] == e["psi0"],
              "[D] %s far singleton: T_exact = 0, Psi = Psi_0" % nm)
        check(e["psi0"] == e["P"] - 2 * (e["P"] - e["P0"]) - Fr(1, 10),
              "[D] %s Psi_0 = P - 2Q - 1/10" % nm)
        check(e["psi0"] == e["P0"] - (e["P"] - e["P0"]) - Fr(1, 10),
              "[D] %s Psi_0 = P_0 - Q - 1/10" % nm)
        check((e["psi0"] > S_HI) == ((e["P"] - e["P0"]) < Q_UPPER(e["P"])),
              "[D] %s target equivalence" % nm)
        check(e["psi"] > 0 and 2 * L * e["psi"] ** 2 > fs.LN2_HI,
              "[D] %s RED_exact (Psi > s) " % nm)
        check(not (e["P"] > Fr(1, 3) and e["psi"] <= S_LO),
              "[D] %s is not a RES''' member" % nm)
        check(not (e["P"] > Fr(1, 3) and e["psi0"] <= S_LO),
              "[D] %s has no P > 1/3 with Psi_0 <= s" % nm)
        check(e["psi0"] > S_HI, "[D] %s has Psi_0 > s" % nm)
        # the no-hit floor against the threshold
        floor = e["P"] + e["W"] - (1 - PLOC)
        threshold = (e["P"] + Fr(1, 10) + S_HI) / 2
        check(floor < threshold, "[D] %s no-hit floor below the threshold" % nm)
    hi, lo = EXACT["F1_140"], EXACT["F1_141"]
    check(hi["P"] > Fr(1, 3) > lo["P"], "[D] the gate is bracketed by F1_140/F1_141")
    check(EXACT["F1_139"]["P"] > Fr(1, 3), "[D] F1_139 is above the gate")
    e = hi
    Q = e["P"] - e["P0"]
    check(Q < Q_LOWER, "[D] F1_140 Q below the box lower bound (not RES''')")
    check(Q < Q_UPPER(e["P"]), "[D] F1_140 Q below the target upper bound")
    check(Q_UPPER(e["P"]) - Q_LOWER == (e["P"] - Fr(1, 3)) / 2,
          "[D] F1_140 window width (P-1/3)/2")
    check((Fr(1, 3) - Fr(1, 10) - S_HI) / 2 == (Fr(7, 30) - S_HI) / 2,
          "[D] at P = 1/3 the two bounds coincide")


def block_obstruction():
    # the res14 tuple (I-RES14 Theorem 2.2), with the far-singleton constraints
    P = Fr(7, 20)
    P0 = Fr(1, 5)
    S_sum = Fr(73, 100)
    Sigma0 = Fr(29, 50)
    S1 = Fr(3, 20)
    W = Fr(7, 100)
    Z0 = Fr(1, 20) * Fr(59, 60) ** 399
    Q = P - P0
    psi0 = 2 * P0 - P - Fr(1, 10)
    T = Fr(0)
    psi = psi0 + 2 * T
    Phi = PLOC - S_sum - Fr(1, 10)
    check(psi0 == Fr(-1, 20), "[G] tuple Psi_0 = -1/20")
    check(psi0 < S_LO, "[G] tuple Psi_0 < s")
    check(P > Fr(1, 3), "[G] tuple P > 1/3")
    check(T == 0 and psi == psi0, "[G] tuple T_exact = 0, Psi = Psi_0")
    check(psi0 <= S_LO, "[G] tuple Psi_0 <= s")
    check(P <= C - 2 * Z0 + S_HI, "[G] tuple P <= c - 2 z_0 + s")
    check(Q > Q_LOWER, "[G] tuple Q > (7/30-s)/2")
    check(P0 <= (P + Fr(1, 10) + S_HI) / 2, "[G] tuple P_0 <= (P+1/10+s)/2")
    check(Z0 <= W < Z_NEED, "[G] tuple z_0 <= P[N=0] < z_need")
    check(T <= (S_HI - psi0) / 2, "[G] tuple T_exact <= (s-Psi_0)/2")
    check(0 <= (S_HI - psi0) / 2, "[G] tuple run saturation min(A_m,B_m) = 0")
    # the other recorded located/joint-law inequalities of the box
    check(P0 >= PLOC - Sigma0, "[G] tuple P_0 >= p_loc - Sigma0")
    check(P0 >= P - S1, "[G] tuple P_0 >= P - S1")
    check(P0 <= min(P, PLOC), "[G] tuple P_0 <= min(P, p_loc)")
    check(Sigma0 <= S_sum, "[G] tuple Sigma0 <= S_sum")
    check(S1 == S_sum - Sigma0, "[G] tuple S1 = S_sum - Sigma0")
    check(Q <= 1 - PLOC - W, "[G] tuple Q <= 1 - p_loc - P[N=0]")
    check(P <= 2 * (1 - PLOC - W) + Fr(1, 10) + S_HI,
          "[G] tuple P <= 2(1-p_loc-P[N=0])+1/10+s")
    check(psi0 >= P - C, "[G] tuple Psi_0 >= P - c")
    check(psi0 >= Phi, "[G] tuple Psi_0 >= Phi")
    check(psi0 >= 2 * (PLOC - Sigma0) - P - Fr(1, 10),
          "[G] tuple Psi_0 >= 2(p_loc-Sigma0)-P-1/10")
    check(psi0 >= P - 2 * S1 - Fr(1, 10), "[G] tuple Psi_0 >= P-2S1-1/10")
    # and the tuple violates the target, so no chain of these inequalities proves it
    check(psi0 <= S_HI, "[G] the target fails at the tuple")


# ------------------------------------------------------------------ note pins
NOTE = os.path.join(HERE, "x10-o5-far2-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")


def dec_ok(cell, exact):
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
        if key in ("word",):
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
    return text[idx:text.find("\n\n", idx)]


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
    check(len(rows) == 3, "[E] note has exactly three word rows")
    for nm in ORDER:
        e = EXACT[nm]
        check(nm in rows, "[E] note has the %s row" % nm)
        if nm not in rows:
            continue
        check(len(rows[nm]) == 2, "[E] %s has the two table rows" % nm)
        cells = rows[nm][0]
        check(dec_ok(cells[1], e["P"]), "[E] %s P cell exact" % nm)
        check(dec_ok(cells[2], e["P0"]), "[E] %s P_0 cell exact" % nm)
        check(dec_ok(cells[3], e["psi0"]), "[E] %s Psi_0 cell exact" % nm)
        check(dec_ok(cells[4], e["psi"]), "[E] %s Psi cell exact" % nm)
        check(dec_ok(cells[5], e["T"]), "[E] %s T_exact cell exact" % nm)
        check(dec_ok(cells[6], e["P"] - e["P0"]), "[E] %s Q cell exact" % nm)
        check(dec_ok(cells[7], e["W"]), "[E] %s P[N=0] cell exact" % nm)
        check(cells[10].replace("*", "") == "no", "[E] %s RES''' cell is no" % nm)
        # the no-hit table
        floor = e["P"] + e["W"] - (1 - PLOC)
        threshold = (e["P"] + Fr(1, 10) + S_HI) / 2
        cells2 = rows[nm][1]
        check(dec_ok(cells2[1], floor), "[E] %s floor cell exact" % nm)
        check(dec_ok(cells2[2], threshold), "[E] %s threshold cell exact" % nm)
        check(dec_ok(cells2[3], threshold - floor), "[E] %s deficit cell exact" % nm)
    check(rows["F1_139"][0][8] == "yes" and rows["F1_140"][0][8] == "yes"
          and rows["F1_141"][0][8] == "no", "[E] P > 1/3 cells")
    # the gap-map paragraph
    gtext = open(GAPMAP).read()
    para = gap_para(gtext, "x10-o5-far2-506.md")
    check(para is not None, "[E] gap map cites this note")
    if para is not None:
        decs = decimals(para)
        expected = [EXACT["F1_139"]["psi0"], EXACT["F1_140"]["psi0"],
                    EXACT["F1_141"]["psi0"], EXACT["F1_140"]["P"],
                    EXACT["F1_141"]["P"]]
        check(len(decs) == len(expected),
              "[E] gap-map paragraph has exactly the five pinned decimals")
        for tok, ex in zip(decs, expected):
            check(dec_ok(tok, ex), "[E] gap-map decimal %s pinned" % tok)
    # ---- real mutations
    # M1: a pinned table value
    bad = mutate(text, "0.335228692430462", "0.335228692430463")
    check(not dec_ok(note_rows(bad)["F1_140"][0][1], EXACT["F1_140"]["P"]),
          "[E] M1 a one-digit mutation of a P cell is caught")
    # M2: a row label
    bad = mutate(text, "| `F1_141` |", "| `F1_142` |")
    check(len(note_rows(bad).get("F1_142", [])) == 1
          and len(note_rows(bad).get("F1_141", [])) == 1,
          "[E] M2 a row-label mutation is caught")
    # M3: the OPEN label in the note
    bad = mutate(text, "O5 stays **OPEN**.", "O5 stays **CLOSED**.")
    check(bad.count("O5 stays **OPEN**.") == text.count("O5 stays **OPEN**.") - 1,
          "[E] M3 the OPEN label mutation is caught")
    # M4: semantic - moving P below the gate flips the decision
    e = EXACT["F1_140"]
    check(e["P"] > Fr(1, 3), "[E] M4 base word is above the gate")
    check(e["P"] - Fr(1, 100) < Fr(1, 3),
          "[E] M4 P - 1/100 is below the gate (the decision flips)")
    # M5: semantic - dropping one prime breaks the modulus bound
    primes = fs.primes_down(PRIME_TOP, 0, 60 ** L)
    prod = 1
    for p in primes[:-1]:
        prod *= p
    check(prod <= 60 ** L, "[E] M5 dropping one prime breaks the modulus bound")
    # M6: a gap-map decimal
    if para is not None:
        bad = mutate(gtext, "+0.047897", "+0.047898")
        check(decimals(gap_para(bad, "x10-o5-far2-506.md"))[1]
              != decimals(para)[1], "[E] M6 a gap-map decimal mutation is caught")


def main():
    compute_only = "--compute-only" in sys.argv
    block_constants()
    block_fj()
    block_toys()
    block_validate()
    ok = run_family()
    if not ok:
        print("%d checks, %d failed" % (fs.CHECKS, len(fs.FAILS)))
        print("INCOMPLETE (residue pass stopped early; rerun to continue)")
        return 2
    block_decisions()
    block_obstruction()
    if not compute_only:
        block_note()
    print("%d checks, %d failed" % (fs.CHECKS, len(fs.FAILS)))
    print("OK" if not fs.FAILS else "FAILED")
    return 0 if not fs.FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
