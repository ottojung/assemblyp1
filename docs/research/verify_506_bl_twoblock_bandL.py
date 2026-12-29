#!/usr/bin/env python3
"""Finite verifier for docs/research/bl-twoblock-bandL-506.md (#506, epsilon=1/20).

Standard library only.

Default mode prints OK and exits 0 on success.  --mutate injects one false
variant into each block, expects every block to catch it, prints
MUTATE: FAIL block ... lines and exits 1 when all four blocks are caught
(exits 2 if any mutation escapes).

Blocks:
  A  Band/regime arithmetic (Lemma B1; exact klog and Full(H)).
  B  Witness B2 and exhaustive two-block certificate check.
  C  End-anchored candidate-head EA_k cost arithmetic.
  L  Relative markdown links resolve from docs/research/.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "bl-twoblock-bandL-506.md"

RHO_NUM = 3307
RHO_DEN = 3136
KAPPA = 32


def klog(x: int) -> int:
    """max j >= 0 with 5^j <= 4^j x, i.e. floor(log_{5/4} x)."""
    j = 0
    p5 = 1
    p4 = 1
    while 5 * p5 <= 4 * p4 * x:
        p5 *= 5
        p4 *= 4
        j += 1
    return j


def bitlen(x: int) -> int:
    return x.bit_length()


def kH(H: int, L: int) -> int:
    return min(klog(H), L // 2)


def full_H(L: int, H: int) -> bool:
    k = kH(H, L)
    return L * (RHO_NUM ** k) * bitlen(H * L) <= KAPPA * H * (RHO_DEN ** k)


def H0_of(h: int, L: int) -> int:
    H = 2 * L
    while H < h:
        H *= 2
    return H


def smallest_period(w: str) -> int:
    n = len(w)
    for p in range(1, n + 1):
        if all(w[i] == w[i % p] for i in range(n)):
            return p
    return n


def count_cyclic_string(S: str, pat: str) -> int:
    """Cyclic occurrences of contiguous pat in S (anchors 0..len(S)-1)."""
    h = len(S)
    m = len(pat)
    T = S + S[: max(0, m - 1)]
    cnt = 0
    start = 0
    while True:
        idx = T.find(pat, start)
        if idx < 0 or idx >= h:
            break
        cnt += 1
        start = idx + 1
    return cnt


def count_points(S: str, points: list[tuple[int, str]]) -> tuple[int, list[int]]:
    """Exact cyclic count and anchors for a point pattern [(column, letter)]."""
    h = len(S)
    # Check rare letters first for speed; this does not change the count.
    ordered = sorted(points, key=lambda p: (0 if p[1] == "C" else 1, p[0]))
    anchors = []
    for y in range(h):
        ok = True
        for col, ch in ordered:
            if S[(y + col) % h] != ch:
                ok = False
                break
        if ok:
            anchors.append(y)
    return len(anchors), anchors


def pattern_points(F: str, s: int, d: int, b1: int, b2: int) -> list[tuple[int, str]]:
    """The (k,d)-pattern of F at offset s: [s,s+b1) union [s+d-b2,s+d)."""
    cols = list(range(s, s + b1)) + list(range(s + d - b2, s + d))
    return [(c, F[c]) for c in cols]


# --------------------------------------------------------------------------
# Block A
# --------------------------------------------------------------------------
def block_A(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    L = 1000
    h = 1600

    if not (400 <= L < h < 2 * L):
        errs.append("band condition 400 <= L < h < 2L failed")
    if H0_of(h, L) != 2000:
        errs.append(f"H0_of(1600,1000)={H0_of(h, L)} != 2000")

    # Exact klog values.  Under --mutate the old off-by-one value 36 is
    # asserted for H=4000, which must be caught.
    exp_k4000 = 36 if mutate else 37
    if klog(2000) != 34:
        errs.append(f"klog(2000)={klog(2000)} != 34")
    if klog(4000) != exp_k4000:
        errs.append(f"klog(4000)={klog(4000)} != {exp_k4000}")
    if klog(8000) != 40:
        errs.append(f"klog(8000)={klog(8000)} != 40")

    # Truth scale k_S = klog(1600) = 33, not floor(L/2) = 500.
    ks = min(klog(h), L // 2)
    if ks != 33:
        errs.append(f"k_S={ks} != 33")
    if not (ks < L // 2):
        errs.append("k_S should be strictly below floor(L/2)")
    if klog(h) != 33:
        errs.append(f"klog(1600)={klog(h)} != 33")
    if ((ks + 1) // 2, ks // 2) != (17, 16):
        errs.append("B2 block split (b1,b2) != (17,16)")

    # Full(H) truth values at L=1000 for H=2000,4000,8000.
    for H, exp_full in [(2000, False), (4000, False), (8000, True)]:
        got = full_H(L, H)
        if got != exp_full:
            errs.append(f"Full({H})={got}, expected {exp_full}")

    # Full(2L) false for L=400..20000 and sampled larger L up to 10^6.
    for L0 in range(400, 20001):
        if full_H(L0, 2 * L0):
            errs.append(f"Full(2L) unexpectedly true at L={L0}")
            break
    for L0 in list(range(20001, 100001, 137)) + [200000, 400000, 10 ** 6]:
        if full_H(L0, 2 * L0):
            errs.append(f"Full(2L) unexpectedly true at sampled L={L0}")
            break

    # L=400 anchor: k(800)=29, bitlen(320000)=19, rho^29*19 > 64.
    L0, H0 = 400, 800
    k0 = kH(H0, L0)
    bl0 = bitlen(H0 * L0)
    if k0 != 29 or bl0 != 19:
        errs.append(f"L=400 anchor k={k0}, bitlen={bl0}, expected 29,19")
    if not ((RHO_NUM ** k0) * bl0 > 64 * (RHO_DEN ** k0)):
        errs.append("L=400 anchor rho^29*19 > 64 failed")

    # Monotonicity sanity on a finite range.
    prev_k = -1
    prev_bl = -1
    for L0 in range(400, 5001):
        k = kH(2 * L0, L0)
        bl = bitlen(2 * L0 * L0)
        if k < prev_k or bl < prev_bl:
            errs.append(f"non-monotone k or bitlen at L={L0}")
            break
        prev_k, prev_bl = k, bl
    return errs


# --------------------------------------------------------------------------
# Block B
# --------------------------------------------------------------------------
def block_B(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    L = 1000
    lam = L - 1
    S = "A" * 1098 + "C" + "A" * 500 + "C"
    h = len(S)
    if h != 1600:
        errs.append(f"len(S)={h} != 1600")
    if not (L < h < 2 * L):
        errs.append("B2 not in band")
    if smallest_period(S) != h:
        errs.append("B2 S is not primitive")

    F = S[100 : 100 + lam]
    if len(F) != lam:
        errs.append(f"len(F)={len(F)} != {lam}")
    if F != "A" * 998 + "C":
        errs.append("B2 window F != A^998 C")
    if smallest_period(F) != lam:
        errs.append(f"B2 F smallest period {smallest_period(F)} != {lam}")
    tau = (lam - L // 2) // 2
    if tau != 249 or smallest_period(F) <= tau:
        errs.append("B2 F is not non-run (period <= tau)")

    k = 33
    b1, b2 = (k + 1) // 2, k // 2
    if (b1, b2) != (17, 16):
        errs.append("B2 k_S split wrong")

    # c(F) = 1, only anchor 100.
    cF, anchorsF = count_points(S, [(i, F[i]) for i in range(lam)])
    if cF != 1 or anchorsF != [100]:
        errs.append(f"c(F)={cF}, anchors={anchorsF}, expected 1,[100]")

    # Contiguous k_S-mer counts.
    kmer_counts: dict[str, int] = {}
    for off in range(lam - k + 1):
        pat = F[off : off + k]
        if pat not in kmer_counts:
            kmer_counts[pat] = count_cyclic_string(S, pat)
    if min(kmer_counts.values()) != 2:
        errs.append(f"min contiguous k_S-mer count {min(kmer_counts.values())} != 2")
    if kmer_counts.get("A" * 33) != 1534:
        errs.append(f"A^33 count {kmer_counts.get('A'*33)} != 1534")
    if kmer_counts.get("A" * 32 + "C") != 2:
        errs.append(f"A^32C count {kmer_counts.get('A'*32+'C')} != 2")

    # End pattern at truth scale k_S=33: count 2 at anchors [100,601].
    end_pts = pattern_points(F, 0, lam, b1, b2)
    c_end, anc_end = count_points(S, end_pts)
    exp_end = 1 if mutate else 2  # mutation: falsely claim end pattern certifies
    if c_end != exp_end:
        errs.append(f"B2 end-pattern count {c_end} != expected {exp_end}")
    if anc_end != [100, 601]:
        errs.append(f"B2 end-pattern anchors {anc_end} != [100,601]")
    if not (min(list(kmer_counts.values()) + [c_end]) > cF):
        errs.append("end-regime family minimum is not > c(F)")

    # End pattern at algorithm scale k(H0=2000)=34 also has count 2.
    k2 = kH(2000, L)
    if k2 != 34:
        errs.append(f"k(2000)={k2} != 34")
    b1_2, b2_2 = (k2 + 1) // 2, k2 // 2
    c_end2, anc_end2 = count_points(S, pattern_points(F, 0, lam, b1_2, b2_2))
    if c_end2 != 2 or anc_end2 != [100, 601]:
        errs.append(f"k=34 end pattern count/anchors {c_end2},{anc_end2} != 2,[100,601]")

    # Exhaustive end-anchored offsets s: d = lam - s.
    cert_s = []
    for s in range(0, lam - k + 1):
        d = lam - s
        c, _ = count_points(S, pattern_points(F, s, d, b1, b2))
        if c == 1:
            cert_s.append(s)
    expected_cert = list(range(480, 497)) if mutate else list(range(481, 498))
    if cert_s != expected_cert:
        errs.append(f"end-anchored certificates {cert_s[:3]}..{cert_s[-3:] if cert_s else []} != {expected_cert[:3]}..")

    # Exhaustive non-end-anchored pairs (s,d): k < d <= lam, 0 <= s,
    # s+d <= lam, s+d != lam.  Every column is <= 997 so every required
    # letter is A; anchors y=0,1,2 must match, giving count >= 3.
    prefix_nonA = [0] * (h + 1)
    for i, ch in enumerate(S):
        prefix_nonA[i + 1] = prefix_nonA[i] + (1 if ch != "A" else 0)

    def all_a(start: int, end: int) -> bool:
        # 0 <= start <= end <= h, no cyclic wrap needed for y in {0,1,2}.
        return prefix_nonA[end] - prefix_nonA[start] == 0

    bad = 0
    checked_pairs = 0
    for s in range(0, lam - k + 1):
        for d in range(k + 1, lam - s + 1):
            if s + d == lam:
                continue  # end-anchored, checked above
            checked_pairs += 1
            if s + d - 1 > 997:
                bad += 1
                continue
            # F columns are all A in this range; verify anchors 0,1,2 match.
            ok3 = True
            for y in (0, 1, 2):
                if not (all_a(y + s, y + s + b1) and all_a(y + s + d - b2, y + s + d)):
                    ok3 = False
                    break
            if not ok3:
                bad += 1
    if checked_pairs != 466095:
        errs.append(f"checked {checked_pairs} non-end-anchored pairs, expected 466095")
    if bad != 0:
        errs.append(f"{bad} non-end-anchored pairs have count < 3")
    return errs


# --------------------------------------------------------------------------
# Block C
# --------------------------------------------------------------------------
def B_sample(k: int, e2: float, X: int) -> float:
    rho = RHO_NUM / RHO_DEN
    Rr = (59 / 56) ** k
    sigma2 = rho ** k
    return (2 * sigma2 + (2 / 3) * (Rr + 1) * e2) / (e2 * e2) * 0.6932 * bitlen(X)


def block_C(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    L = 1000
    H = 2000
    h = 1600
    u = 3
    k = kH(H, L)
    if k != 34:
        errs.append(f"k(2000)={k} != 34")

    V = 2 * H
    qea_max = 3 * V * (L - k)
    if qea_max > 6 * H * L:
        errs.append(f"|Q_EA| bound {qea_max} > {6*H*L}")

    # Exact union-bound expression with |Q_EA| <= 6HL.
    union_bound = (6 * H * L) * 2 / (8192 * H * L * L)
    if union_bound > 2 ** -12:
        errs.append(f"union bound {union_bound} > 2^-12")
    if not (3 / (2048 * L) < 2 ** -12):
        errs.append("3/(2048L) < 2^-12 failed")

    e2 = 1 / (5 * H)
    X = 8192 * H * L * L
    m2 = B_sample(k, e2, X)
    if not (3.0e10 < m2 < 5.0e10):
        errs.append(f"m2={m2} out of (3e10,5e10)")
    if not (3.70e10 < m2 < 3.72e10):
        errs.append(f"m2={m2} out of tight expected range")

    work_per_read = 36 * H * L
    if work_per_read != 72_000_000:
        errs.append(f"36HL={work_per_read} != 72000000")

    total = m2 * work_per_read
    c_x2 = 1.5e11
    c_B = 1 / 52500
    budget = c_x2 * c_B * (h ** 4) * u
    ratio = 2.0 if mutate else total / budget  # mutation: impossible cost share
    if not (0.04 < ratio < 0.06):
        errs.append(f"cost share {ratio} not in (0.04,0.06)")
    if total > budget:
        errs.append("total work exceeds budget")
    return errs


# --------------------------------------------------------------------------
# Block L
# --------------------------------------------------------------------------
def block_L(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    if not NOTE.exists():
        return [f"missing note {NOTE}"]
    text = NOTE.read_text(encoding="utf-8")
    raw_links = re.findall(r"\[[^\]]+\]\(([^)]+)\)", text)
    if not raw_links:
        errs.append("note has no markdown links")

    checked = 0
    mutated = False
    for raw in raw_links:
        target = raw.strip()
        if not target or target.startswith(("#", "http://", "https://", "mailto:")):
            continue
        clean = target.split("#", 1)[0].split("?", 1)[0]
        if not clean:
            continue
        if mutate and not mutated and clean.endswith("two-block-certificates-506.md"):
            clean = "no-such-file-506.md"  # mutation: inject a broken target
            mutated = True
        p = (HERE / clean).resolve()
        checked += 1
        if not p.exists():
            errs.append(f"broken relative link: {raw}")
    if checked == 0:
        errs.append("no relative links checked")
    if mutate and not mutated:
        errs.append("mutation target link not found")
    return errs


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("L", block_L)]

    if args.mutate:
        caught = 0
        for name, fn in blocks:
            errs = fn(True)
            if errs:
                caught += 1
                print(f"MUTATE: FAIL block {name}: {errs[0]}")
            else:
                print(f"MUTATE: block {name} unexpectedly passed")
        if caught == len(blocks):
            print(f"MUTATE: caught {caught}/{len(blocks)} blocks")
            return 1
        print(f"MUTATE: caught only {caught}/{len(blocks)} blocks")
        return 2

    ok = True
    for name, fn in blocks:
        errs = fn(False)
        if errs:
            ok = False
            for e in errs:
                print(f"FAIL block {name}: {e}")
    if ok:
        print("OK: verify_506_bl_twoblock_bandL.py passed (A,B,C,L)")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
