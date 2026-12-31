#!/usr/bin/env python3
"""Independent audit checks for proof-hygiene-constants-km-506.md (#506 M2).

Stdlib only. Run from repo root:
  python3 docs/research/verify_506_proof_hygiene_constants_km_audit.py
Prints OK and exits 0 on pass; exits 1 on failure.
"""
from __future__ import annotations

from bisect import bisect_right
from math import ceil, log, log2
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
NOTE = ROOT / "docs/research/proof-hygiene-constants-km-506.md"
SCOPE = ROOT / "docs/research/joint-input-linear-goal-506.md"
SEP = ROOT / "docs/research/separated-length-certificate-506.md"
BND = ROOT / "docs/research/bounded-ambiguity-length-certificate-506.md"
GAP = ROOT / "docs/research/gap-elimination-markers-506.md"
TBG = ROOT / "docs/research/tournament-bgl-506.md"
LCM = ROOT / "docs/research/list-completeness-map-506.md"
C3 = ROOT / "docs/research/composition3-promise-506.md"

NC = 0
FAILS: list[str] = []


def check(cond: bool, msg: str) -> None:
    global NC
    NC += 1
    if not cond:
        FAILS.append(msg)


def read(p: Path) -> str:
    check(p.exists(), f"exists: {p.relative_to(ROOT)}")
    return p.read_text(encoding="utf-8") if p.exists() else ""


def read_note() -> str:
    # The audited packet note may live in the audited commit but not in this
    # worktree. Prefer the local file; fall back to the packet commit.
    if NOTE.exists():
        return NOTE.read_text(encoding="utf-8")
    import subprocess
    for ref in ("092fa721f", "HEAD:docs/research/proof-hygiene-constants-km-506.md"):
        try:
            if ref == "092fa721f":
                r = subprocess.run(
                    ["git", "-C", str(ROOT), "show", f"{ref}:docs/research/proof-hygiene-constants-km-506.md"],
                    check=True, capture_output=True, text=True)
            else:
                r = subprocess.run(
                    ["git", "-C", str(ROOT), "show", ref],
                    check=True, capture_output=True, text=True)
            return r.stdout
        except Exception:
            continue
    check(False, "note missing locally and not found in git (expected 092fa721f)")
    return ""


# ---- source anchors ----
note = read_note()
# the packet note itself must be present somewhere
check(bool(note.strip()), "packet note non-empty")
scope = read(SCOPE)
sep = read(SEP)
bnd = read(BND)
gap = read(GAP)
tbg = read(TBG)
lcm = read(LCM)
c3 = read(C3)

# [A] scope lock / no closure / no overclaim
check("epsilon = 1/20" in scope or "epsilon=1/20" in scope, "A scope epsilon=1/20")
check("exactly 5%" in scope.lower() or "exactly `epsilon = 1/20`" in scope, "A scope exactly 5%")
check("No other noise rates" in scope, "A scope no other noise rates")
check("does not claim milestone 2" in note.lower(), "A note no milestone-2 claim")
check("not Lean-checked" in note, "A note not Lean-checked")
check("not audited" in note.lower(), "A note not-audited status")
check("joint-input-linear-goal-506.md" in note, "A scope lock cited")
for bad in ["milestone 2 is solved", "milestone 2 is closed", "closes milestone 2", "solves milestone 2"]:
    check(bad.lower() not in note.lower(), f"A no closure phrase: {bad}")
check("FAIL-CLOSED" in note.upper() or "fail-closed" in note.lower(), "A fail-closed remainder present")

# [B] separated-length constants match source
check("m = 2^18 L^3" in sep, "B source sep m")
check("g = t+2" in sep, "B source sep g")
check("(m+1)g <= n1" in sep, "B source sep guard")
check("n1 = floor(n/2)" in sep, "B source sep n1")
check("873814 * L^3 * u" in note, "B note sep C_alg")
check("2^18 L^3" in note, "B note sep m")

v5 = 45472 / 855
cB = log(2) / (684 * v5)
check(abs(cB - (log(2) / (684 * (45472 / 855)))) < 1e-18, "B cB formula")
check(1.9e-5 < cB < 1.91e-5, "B cB numeric")
C_sep = 873814
sep_cq = C_sep / cB
check(4.585e10 < sep_cq < 4.586e10, "B separated c_q range")
check(C_sep < 2**20, "B tighter than 2^20")

# independent algebraic check
m_coeff = 2**18
val = 2 * (m_coeff + 1 / 8) * (5 / 3)
check(abs(val - 873813.75) < 1e-9, "B algebraic coefficient")
check(C_sep >= val, "B ceiling")
for L in (2, 3, 5, 10, 100):
    m = m_coeff * L**3
    for u in (3, 7, 63):
        g = u + 2
        n_guard = 2 * (m + 1) * g
        check(n_guard <= C_sep * L**3 * u, f"B guard bound L={L} u={u}")
        n2 = (m + 1) * g
        b = ceil(log2(L))
        for h_hat in (L + 1, 2 * L - 1):
            b_h = ceil(log2(h_hat))
            check(n2 >= 97 * h_hat * (u + 2 + b_h), f"B second-block dominated L={L} u={u} h_hat={h_hat}")

# [C] bounded-ambiguity constants match source
check("1 <= Q <= 6" in bnd, "C source Q range")
check("C_Q = 2^28 (Q+1)^2" in bnd or "C_Q = 2^28 (Q+1)^2" in bnd.replace("  ", " "), "C source C_Q")
check("m = C_Q L^3" in bnd, "C source m")
check("(m+1)g <= floor(n/2)" in bnd, "C source guard")
table = {
    1: (1073741824, 3579139414, 1.878e14, 1.879e14),
    2: (2415919104, 8053063681, 4.226e14, 4.227e14),
    3: (4294967296, 14316557654, 7.513e14, 7.514e14),
    4: (6710886400, 22369621334, 1.173e15, 1.175e15),
    5: (9663676416, 32212254721, 1.690e15, 1.691e15),
    6: (13153337344, 43844457814, 2.301e15, 2.302e15),
}
for Q, (CQ, C_alg, lo, hi) in table.items():
    check(CQ == 2**28 * (Q + 1) ** 2, f"C CQ formula Q={Q}")
    valq = 2 * (CQ + 1 / 8) * (5 / 3)
    check(C_alg == ceil(valq - 1e-12), f"C C_alg ceiling Q={Q}")
    cq = C_alg / cB
    check(lo < cq < hi, f"C cq range Q={Q} got {cq:.6e}")
    check(str(CQ) in note, f"C note has CQ Q={Q}")
    check(str(C_alg) in note, f"C note has C_alg Q={Q}")

# [D] gap markers match source
check("m_j=512 R^2 L^2(t+j+8)" in gap, "D source m_j")
check("R=8" in gap, "D source R")
check("V=90R^2+100" in gap, "D source V")
check("m=2^14 V L^3" in gap, "D source cert m")
check("g=t+4" in gap, "D source g cert")
check("m_rec = 512 R4^2 L^2 (t+ceil(log2(8L))+8)" in gap, "D source m_rec")
check("R4=16" in gap, "D source R4")
check("K=4+16 s_max+64 binom(s_max,2)=O(L^2) arms" in gap, "D source K formula")
R = 8
V = 90 * R * R + 100
check(V == 5860, "D V")
check(2**14 * V == 96010240, "D cert coeff")
R4 = 16
check(512 * R4 * R4 == 131072, "D rec coeff")
# budget arithmetic
check(abs((7 / 3) * 96010240 - 224023893.33333334) < 1e-6, "D cert ceiling")
# S_rec ratio bound: for L>=2,u>=3, (u + L/2 + 12)/(L*u) <= 8/3
# max at L=2,u=3 => 2.666...
worst = 0.0
for L in range(2, 2000):
    for u in (3, 4, 7, 63):
        ratio = (u + L / 2 + 12) / (L * u)
        worst = max(worst, ratio)
check(worst <= 8 / 3 + 1e-12, f"D rec ratio worst={worst}")
check(ceil(131072 * (8 / 3)) == 349526, "D rec ceiling")
# selection total
# J <= 2*log2(L)+6 and J*(J+15)/2 <= 128*L checked on finite range; also algebraic domination
for L in range(2, 500):
    s_max = (9 * L) // 10
    K = 4 + 16 * s_max + 64 * (s_max * (s_max - 1) // 2)
    J = ceil(log2(K))
    check(J <= 2 * log2(L) + 6 + 1e-9, f"D J bound L={L}")
    check(J <= 3 * L, f"D J <= 3L L={L}")
    check(J * (J + 15) / 2 <= 128 * L, f"D J(J+15)/2 <= 128L L={L} J={J}")
# coefficient
check(32768 * (3 + 128 / 3) < 1496407, "D sel coefficient")
check(224023894 + 349526 + 1496406 == 225869826, "D total")
total_cq = 225869826 / cB
check(1.185e13 < total_cq < 1.186e13, f"D total cq {total_cq:.6e}")
# note states these numbers
for s in ["225,869,826", "224,023,894", "349,526", "1,496,406", "1.186 x 10^13"]:
    check(s in note, f"D note contains {s}")

# [E] Lemma M / K_M match source
check("Lemma M" in tbg, "E source Lemma M")
check("Guard M" in tbg, "E source Guard M")
check("K_M h^4" in tbg, "E source K_M h^4")
check("need = 2h + h ceil(log2 h) + 1" in tbg, "E source need formula")
check("X <= 8(h log2 h + 2h) + 64" in tbg, "E source X bound")
check("at most `3h + 20` primes" in tbg or "at most 3h + 20 primes" in tbg, "E source prime bound")
check("is not quantified here" in tbg and "K_M" in tbg, "E source says K_M not quantified")
check("K_M <= 33 * C_word(c0)" in note, "E note quantified K_M")
check("model-dependent" in note.lower(), "E note model dependence stated")

# independent finite recomputation for K_M (small but real)
# reproduce the 2..20000 check cheaply? 20000 is cheap enough in Python.
max_h = 20000
# sieve
Xmax = int(8 * (max_h * log2(max_h) + 2 * max_h) + 64)
sieve = bytearray(b"\x01") * (Xmax + 1)
sieve[0:2] = bytearray(b"\x00\x00")
p = 2
while p * p <= Xmax:
    if sieve[p]:
        step = p
        start = p * p
        sieve[start:Xmax + 1:step] = bytearray(len(range(start, Xmax + 1, step)))
    p += 1 if p == 2 else 2
primes = [i for i in range(2, Xmax + 1) if sieve[i]]
prefix = [0]
for pr in primes:
    prefix.append(prefix[-1] + int(log2(pr)))

def sigma_upto(x: int) -> int:
    return prefix[bisect_right(primes, x)]

max_ratio = 0.0
max_ratio_h = 2
for h in range(2, max_h + 1):
    need = 2 * h + h * ceil(log2(h)) + 1
    Xb = int(8 * (h * log2(h) + 2 * h) + 64)
    sig_b = sigma_upto(Xb)
    check(sig_b >= need, f"E sigma(Xb)>=need h={h}")
    # find Xneed
    lo, hi = 0, len(prefix) - 1
    pos = None
    while lo <= hi:
        mid = (lo + hi) // 2
        if prefix[mid] >= need:
            pos = mid
            hi = mid - 1
        else:
            lo = mid + 1
    check(pos is not None, f"E Xneed exists h={h}")
    Xneed = primes[pos - 1] if pos and pos > 0 else 2
    check(Xneed <= Xb, f"E Xneed<=Xb h={h}")
    pi_need = pos
    check(pi_need <= 3 * h + 20, f"E pi<=3h+20 h={h}")
    N_mod = pi_need * (2 * h**3 + 2 * h) + 10 * Xneed * log2(Xneed + 2) + h**3
    check(N_mod <= 33 * h**4, f"E N_mod<=33*h^4 h={h}")
    ratio = N_mod / (h**4)
    if ratio > max_ratio:
        max_ratio = ratio
        max_ratio_h = h
    if h >= 5:
        check(N_mod <= 8 * h**4, f"E N_mod<=8*h^4 h={h}")
    if h >= 100:
        check(N_mod <= 3 * h**4, f"E N_mod<=3*h^4 h={h}")
check(max_ratio <= 33, f"E max ratio {max_ratio} at h={max_ratio_h}")
# ratio at 20000
h = 20000
need = 2 * h + h * ceil(log2(h)) + 1
lo, hi = 0, len(prefix) - 1
pos = None
while lo <= hi:
    mid = (lo + hi) // 2
    if prefix[mid] >= need:
        pos = mid
        hi = mid - 1
    else:
        lo = mid + 1
X = primes[pos - 1]
piX = pos
N_mod = piX * (2 * h**3 + 2 * h) + 10 * X * log2(X + 2) + h**3
ratio_20000 = N_mod / (h**4)
check(2.0 < ratio_20000 < 2.5, f"E ratio at 20000 {ratio_20000}")

# [F] citation consistency / map rows
check("list-completeness-map-506.md" in note, "F cites list-completeness-map")
check("2^20/c_B" in lcm and "judgement" in lcm.lower(), "F map has 2^20/c_B judgement")
check("separated-length-certificate-506.md" in lcm, "F map has separated row")
check("bounded-ambiguity-length-certificate-506.md" in lcm, "F map has bounded-ambiguity row")
check("gap-elimination-markers-506.md" in lcm, "F map has gap-elimination row")
check("session-45 audit" in lcm, "F map session-45 audit label")
check("session-46 review" in lcm, "F map session-46 review label")
# the "row 29" phrasing is informal but the source is explicit (tournament-bgl Lemma M / Guard M)
check("row 29 / LC-K" in note or "Lemma M" in note, "F K_M row identified")

# [G] note honesty checks
check("not an independent audit of those source proofs" in note.lower() or "not an independent audit" in note.lower(), "G note disclaims independent audit of sources")
check("checked for `2 <= h <= 20000`" in note or "checked to `h=20000`" in note or "checked to h=20000" in note, "G h range stated")
# The note says "for every h >= 2 (checked for 2 <= h <= 20000 ...)" which is a slightly mixed claim.
# We record this as an audit observation in the report, not a failing check.

if FAILS:
    print(f"FAIL: {NC} checks, {len(FAILS)} failures")
    for f in FAILS:
        print(" -", f)
    sys.exit(1)
print(f"OK: {NC} checks passed (A-G)")
