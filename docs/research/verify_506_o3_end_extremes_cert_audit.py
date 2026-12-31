#!/usr/bin/env python3
"""Independent audit verifier for o3-end-extremes-cert-506.md (commit ad011e3eb, #506 M2).

Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_end_extremes_cert_audit.py
  python3 -I docs/research/verify_506_o3_end_extremes_cert_audit.py --mutate

--mutate makes every audit block fail (exit 1).
"""
from __future__ import annotations

import os
import random
import subprocess
import sys

MUT = "--mutate" in sys.argv
HERE = os.path.dirname(__file__)
SOURCE_WORKTREE = "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_family7_506"
SOURCE_NOTE = os.path.join(SOURCE_WORKTREE, "docs/research/o3-end-extremes-cert-506.md")
SOURCE_VER = os.path.join(SOURCE_WORKTREE, "docs/research/verify_506_o3_end_extremes_cert.py")
AUDIT_NOTE = os.path.join(HERE, "o3-end-extremes-cert-506-audit.md")

LET = "ACGT"


def ext(S: str, n: int) -> str:
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[: h + n]


def is_prim(S: str) -> bool:
    return (S + S).find(S, 1) == len(S)


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while p5 <= p4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j - 1


def kS_of(h: int, L: int) -> int:
    return min(klog(h), L // 2)


class Counts:
    def __init__(self, S: str, maxlen: int):
        self.S = S
        self.h = len(S)
        self.T = ext(S, maxlen + 2)
        self.full = (1 << self.h) - 1
        self._bylen: dict[int, dict[str, int]] = {}

    def masks_of_len(self, n: int) -> dict[str, int]:
        if n not in self._bylen:
            d: dict[str, int] = {}
            T = self.T
            for y in range(self.h):
                u = T[y:y + n]
                d[u] = d.get(u, 0) | (1 << y)
            self._bylen[n] = d
        return self._bylen[n]

    def m(self, u: str) -> int:
        return self.masks_of_len(len(u)).get(u, 0)

    def rot(self, M: int, t: int) -> int:
        h = self.h
        t %= h
        if t == 0:
            return M
        return ((M >> t) | (M << (h - t))) & self.full

    def pat(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()

    def string(self, u: str) -> int:
        return self.m(u).bit_count()


def make_witness(cols: tuple[int, int, int], seed: int) -> tuple[str, int, int]:
    rng = random.Random(seed)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    for pos, off in zip((2000, 3500, 5000), cols):
        S[pos:pos + 999] = Z[:]
        old = S[pos + off]
        choices = [c for c in LET if c != old]
        S[pos + off] = choices[0]
    return "".join(S), 1000, 7000


def end_sweep_members(lam: int, b: int) -> list[list[tuple[int, int]]]:
    members = []
    for m in range(0, lam - b + 1):
        segs = [(0, b), (m, m + b), (lam - b, lam)]
        segs.sort()
        merged = []
        for s, e in segs:
            if not merged or s > merged[-1][1]:
                merged.append([s, e])
            else:
                merged[-1][1] = max(merged[-1][1], e)
        members.append([(s, e - s) for s, e in merged])
    return members


def covers(cols: list[int], blocks: list[tuple[int, int]]) -> bool:
    for col in cols:
        if not any(s <= col < s + blen for s, blen in blocks):
            return False
    return True


def clamp_middle(a2: int, b: int, lam: int) -> int:
    return min(max(a2 - b // 2, 0), lam - b)


def block_A() -> tuple[str, bool, str]:
    # Source verifier passes.
    if MUT:
        return ("A", False, "mutated")
    r = subprocess.run([sys.executable, "-I", SOURCE_VER], capture_output=True, text=True)
    ok = r.returncode == 0 and "OK: o3-end-extremes-cert verifier passed" in r.stdout
    return ("A", ok, f"rc={r.returncode} tail={r.stdout.strip().splitlines()[-1] if r.stdout.strip() else ''}")


def block_B() -> tuple[str, bool, str]:
    # Source verifier --mutate exits 1.
    if MUT:
        return ("B", False, "mutated")
    r = subprocess.run([sys.executable, "-I", SOURCE_VER, "--mutate"], capture_output=True, text=True)
    ok = r.returncode == 1 and "FAIL:" in (r.stdout + r.stderr)
    return ("B", ok, f"rc={r.returncode}")


def block_C() -> tuple[str, bool, str]:
    # Lemma 1 cover formula: clamped middle block contains a2.
    rng = random.Random(506801)
    bad = []
    for _ in range(500):
        lam = rng.randint(50, 2000)
        b = rng.randint(1, lam)
        a2 = rng.randint(0, lam - 1)
        m = clamp_middle(a2, b, lam)
        if not (0 <= m <= lam - b):
            bad.append(("range", a2, b, lam, m))
        if not (m <= a2 < m + b):
            bad.append(("cover", a2, b, lam, m))
    # edge cases
    for lam, b, a2 in [(999, 13, 0), (999, 13, 998), (999, 13, 986), (100, 1, 99), (100, 100, 50)]:
        m = clamp_middle(a2, b, lam)
        if not (m <= a2 < m + b):
            bad.append(("edge", a2, b, lam, m))
    if MUT:
        bad.append(("mutated",))
    return ("C", len(bad) == 0, f"500 random + 5 edge cases, bad={bad[:2]}")


def block_D() -> tuple[str, bool, str]:
    # Lemma 2 as stated is FALSE (counterexample).
    lam = 999
    b = 13
    cols = (1, 5, 700)
    a1, a2, a3 = cols
    stated_hyp = (a1 < b) and (b <= a3 < lam - b) and (a3 - a2 >= b)
    covered = None
    for m in range(0, lam - b + 1):
        blks = [(0, b), (m, b), (lam - b, b)]
        if covers(list(cols), blks):
            covered = m
            break
    ok = stated_hyp and covered == 688
    if MUT:
        ok = False
    return ("D", ok, f"stated_hyp={stated_hyp} cover_m={covered} cols={cols} b={b} lam={lam}")


def block_E() -> tuple[str, bool, str]:
    # Repaired Lemma 2 holds: a1<b, a2>=b, a3<lam-b, a3-a2>=b => no end-sweep cover.
    rng = random.Random(506802)
    checked = 0
    bad = []
    for _ in range(400):
        b = rng.randint(2, 40)
        lam = rng.randint(6 * b, 20 * b)
        a1 = rng.randint(0, b - 1)
        a2 = rng.randint(b, lam - 2 * b - 1)
        a3 = rng.randint(a2 + b, lam - b - 1)
        # repaired hypothesis
        if not (a1 < b and a2 >= b and a3 < lam - b and a3 - a2 >= b):
            continue
        for m in range(0, lam - b + 1):
            blks = [(0, b), (m, b), (lam - b, b)]
            if covers([a1, a2, a3], blks):
                bad.append((a1, a2, a3, b, lam, m))
                break
        checked += 1
    if MUT:
        bad.append(("mutated",))
    return ("E", len(bad) == 0 and checked > 100, f"checked={checked} bad={bad[:1]}")


def block_F() -> tuple[str, bool, str]:
    # Proposition 3 witness recomputed.
    L = 1000
    lam = L - 1
    h = 7000
    kS = kS_of(h, L)
    b = (kS + 2) // 3
    cols = (5, 450, 993)
    S, _, _ = make_witness(cols, seed=50661)
    F = S[0:lam]
    C = Counts(S, lam + 2)
    cF = C.string(F)
    reasons = []
    if not is_prim(S):
        reasons.append("not-prim")
    if cF != 1:
        reasons.append(f"cF={cF}")
    if kS != 39 or b != 13:
        reasons.append(f"kS={kS} b={b}")
    T = ext(S, lam + 2)
    for pos, off in zip((2000, 3500, 5000), cols):
        diff = [j for j in range(lam) if T[pos + j] != F[j]]
        if diff != [off]:
            reasons.append(f"diff@{pos}={diff[:5]}")
    if not (cols[0] < b and cols[2] >= lam - b):
        reasons.append("not-end-extremes")
    b1 = (kS + 1) // 2
    b2e = kS // 2
    end2 = C.pat([(0, F[0:b1]), (lam - b2e, F[lam - b2e:lam])])
    if end2 != 2:
        reasons.append(f"end2={end2}")
    cover_certs = 0
    cover_count = 0
    for blks in end_sweep_members(lam, b):
        if covers(list(cols), blks):
            cover_count += 1
            mpairs = [(s, F[s:s + blen]) for s, blen in blks]
            if C.pat(mpairs) == cF:
                cover_certs += 1
    if cover_count == 0 or cover_certs == 0:
        reasons.append(f"cover={cover_count} cert={cover_certs}")
    # data anchored
    da_segs = sorted((max(0, min(lam - b, a - b // 2)), max(0, min(lam - b, a - b // 2)) + b) for a in cols)
    merged = []
    for s, e in da_segs:
        if not merged or s > merged[-1][1]:
            merged.append([s, e])
        else:
            merged[-1][1] = max(merged[-1][1], e)
    da = C.pat([(s, F[s:e]) for s, e in merged])
    if da != cF:
        reasons.append(f"da={da}")
    if MUT:
        reasons.append("mutated")
    return ("F", len(reasons) == 0, f"cF={cF} end2={end2} cover={cover_count} cert={cover_certs} da={da} reasons={reasons}")


def block_G() -> tuple[str, bool, str]:
    # Proposition 4 witness recomputed and satisfies repaired hypothesis.
    L = 1000
    lam = L - 1
    h = 7000
    kS = kS_of(h, L)
    b = (kS + 2) // 3
    cols = (5, 300, 700)
    S, _, _ = make_witness(cols, seed=50662)
    F = S[0:lam]
    C = Counts(S, lam + 2)
    cF = C.string(F)
    reasons = []
    if not is_prim(S):
        reasons.append("not-prim")
    if cF != 1:
        reasons.append(f"cF={cF}")
    T = ext(S, lam + 2)
    for pos, off in zip((2000, 3500, 5000), cols):
        diff = [j for j in range(lam) if T[pos + j] != F[j]]
        if diff != [off]:
            reasons.append(f"diff@{pos}={diff[:5]}")
    a1, a2, a3 = cols
    if not (a1 < b and b <= a3 < lam - b):
        reasons.append("not-left-cap-right-int")
    if not (a2 >= b):
        reasons.append("a2-left-captured-too")  # repaired hypothesis needs this
    if not (a3 - a2 >= b):
        reasons.append("not-separated")
    cover_count = 0
    cert_count = 0
    for blks in end_sweep_members(lam, b):
        if covers(list(cols), blks):
            cover_count += 1
        mpairs = [(s, F[s:s + blen]) for s, blen in blks]
        if C.pat(mpairs) == cF:
            cert_count += 1
    if cover_count != 0 or cert_count != 0:
        reasons.append(f"cover={cover_count} cert={cert_count}")
    da_segs = sorted((max(0, min(lam - b, a - b // 2)), max(0, min(lam - b, a - b // 2)) + b) for a in cols)
    merged = []
    for s, e in da_segs:
        if not merged or s > merged[-1][1]:
            merged.append([s, e])
        else:
            merged[-1][1] = max(merged[-1][1], e)
    da = C.pat([(s, F[s:e]) for s, e in merged])
    if da != cF:
        reasons.append(f"da={da}")
    b1 = (kS + 1) // 2
    b2e = kS // 2
    end2 = C.pat([(0, F[0:b1]), (lam - b2e, F[lam - b2e:lam])])
    if end2 < 2:
        reasons.append(f"end2={end2}")
    if MUT:
        reasons.append("mutated")
    return ("G", len(reasons) == 0, f"cF={cF} end2={end2} cover={cover_count} cert={cert_count} da={da} reasons={reasons}")


def block_H() -> tuple[str, bool, str]:
    # Scope/no-closure/link checks.
    text = open(SOURCE_NOTE).read() if os.path.exists(SOURCE_NOTE) else ""
    audit = open(AUDIT_NOTE).read() if os.path.exists(AUDIT_NOTE) else ""
    reasons = []
    for needle in [
        "No M2 closure claim is made",
        "epsilon = 1/20",
        "not independently audited; not Lean-checked",
        "does not",
    ]:
        if needle not in text and needle not in text.replace("\n", " "):
            reasons.append(f"missing:{needle[:30]}")
    for needle in [
        "FAIL (defensible repair identified; no M2 closure claim)",
        "R-O3EE-1",
        "Counterexample",
    ]:
        if needle not in audit:
            reasons.append(f"audit-missing:{needle[:30]}")
    # relative links from source note
    for link in [
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "joint-input-linear-goal-506.md",
        "list-completeness-map-v2-506.md",
        "verify_506_o3_end_extremes_cert.py",
    ]:
        if link not in text:
            reasons.append(f"link:{link}")
        # resolve relative to source note dir
        p = os.path.join(os.path.dirname(SOURCE_NOTE), link)
        if not os.path.exists(p):
            reasons.append(f"unresolved:{link}")
    if MUT:
        reasons.append("mutated")
    return ("H", len(reasons) == 0, f"reasons={reasons}" if reasons else "scope/no-closure/links OK")


def main() -> int:
    blocks = [block_A, block_B, block_C, block_D, block_E, block_F, block_G, block_H]
    ok_all = True
    for fn in blocks:
        name, good, detail = fn()
        status = "OK" if good else "FAIL"
        print(f"[{name}] {status} {detail}")
        ok_all = ok_all and good
    if ok_all:
        print("OK: 8 checks passed")
        return 0
    print("FAIL: audit verifier failed")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
