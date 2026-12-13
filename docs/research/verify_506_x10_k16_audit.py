#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-k16-audit-506.md.

Independent audit of docs/research/x10-k16-506.md and its verifier
docs/research/verify_506_x10_k16.py.  Standard library and fractions only;
exact integer / Fraction arithmetic; no randomness; no floating point in any
decision or printed value.

The script re-derives, with its own code,
  [A] the 5% channel algebra and the projected channel P(c, s);
  [B] the exact projected read laws at h = L (the X10' slice) for L = 2, 3
      (all truths) and L = 4 (a few truths);
  [C] the four-marker reversal family at m = 182: an independent k* by
      longest common run, the window-set definition at the boundary,
      primitivity, classes, R1 multiplicity, period defects and the full
      spectrum equality D_k(S) = D_k(T) for every k <= m;
  [D] the twelve-marker projection family at m = 34, 35, 182: primitivity,
      distinct classes, k* >= 16 (direct at m = 34), R1 multiplicity,
      9-mer counts, period defects >= 12, the A/C projection identity and
      the separating G/G count;
  [E] the longest-common-run formula for k* against the window-set
      definition on every primitive binary word of length 2..10;
  [F] the total-variation counterexample for Lemma 5.1 of the audited note
      (exact Fractions): TV = 2^{1-v} > 2^-v is attained while both
      estimates err with probability 2^-v, and the success bound
      1/2 + 2^-v < 1 - 2^-u still holds;
  [G] orientation facts: the labelled A/C asymmetry is negated by reversal,
      fixed by (G T), and read off the A/C projection;
  [H] exact rational brackets 69/100 < ln 2 < 7/10 and e^2 < 10 (the audited
      note claims to recompute (I-LN) but its verifier does not);
  [I] the NP1-home period scan: exact minimum Hamming defects >= 12 (the
      audit note's strengthening of the audited verifier's >= 2).

All-parameter statements are proofs in the audit note; this script is
evidence for the listed finite instances only.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial
import sys

CHECKS = 0


def check(cond: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)


ALPHABET = "ACGT"


# ---------------------------------------------------------------------------
# independent word utilities (exact, integer only)
# ---------------------------------------------------------------------------

def windows(word: str, k: int) -> list[str]:
    """The L cyclic k-windows of a circular word, in order."""
    L = len(word)
    ext = word * ((k + L - 1) // L + 1)
    return [ext[i:i + k] for i in range(L)]


def spectrum(word: str, k: int) -> Counter:
    return Counter(windows(word, k))


def is_primitive(word: str) -> bool:
    L = len(word)
    for p in range(1, L):
        if all(word[i] == word[(i + p) % L] for i in range(L)):
            return False
    return True


def longest_common_run(word: str) -> int:
    """max over shifts d != 0 of the longest cyclic run of matches."""
    L = len(word)
    best = 0
    for d in range(1, L):
        mism = [i for i in range(L) if word[i] != word[(i + d) % L]]
        if not mism:
            return L
        start = mism[0]
        cur = 0
        for t in range(1, L + 1):
            i = (start + t) % L
            if word[i] == word[(i + d) % L]:
                cur += 1
                if cur > best:
                    best = cur
            else:
                cur = 0
    return best


def kstar_run(word: str) -> int:
    """k* = max(9, 1 + longest repeated window), from the run formula."""
    return max(9, longest_common_run(word) + 1)


def kstar_window(word: str) -> int:
    """The definition: min k >= 9 with L pairwise distinct cyclic windows."""
    L = len(word)
    for k in range(9, L + 1):
        if len(spectrum(word, k)) == L:
            return k
    # L < 9: every k >= 9 window is the whole periodic word stretched, so
    # the L windows are distinct exactly when the word is primitive
    if len(spectrum(word, 9)) == L:
        return 9
    raise AssertionError("a primitive word has distinct windows")


def r1_nonloop_multiplicity(word: str) -> int:
    """max over 8-mer vertices of the total non-loop out multiplicity."""
    out: Counter = Counter()
    for edge, mult in spectrum(word, 9).items():
        if edge[:8] != edge[1:]:
            out[edge[:8]] += mult
    return max(out.values()) if out else 0


def r1_nonloop_distinct(word: str) -> int:
    """max over 8-mer vertices of the number of distinct non-loop out-edges."""
    out: dict[str, set[str]] = {}
    for edge in spectrum(word, 9):
        if edge[:8] != edge[1:]:
            out.setdefault(edge[:8], set()).add(edge[1:])
    return max((len(v) for v in out.values()), default=0)


def max_cyclic_run(word: str, ch: str) -> int:
    L = len(word)
    best = cur = 0
    for c in word + word:
        if c == ch:
            cur += 1
            if cur > best:
                best = cur
        else:
            cur = 0
    return min(best, L)


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def period_defect(word: str, p: int) -> int:
    """Exact min Hamming distance from `word` to a p-periodic word (p | L)."""
    L = len(word)
    blocks: list[Counter] = [Counter() for _ in range(p)]
    for i, c in enumerate(word):
        blocks[i % p][c] += 1
    return L - sum(max(b.values()) for b in blocks)


def same_rotation_class(a: str, b: str) -> bool:
    return len(a) == len(b) and any(a == b[r:] + b[:r] for r in range(len(b)))


def marker_word(length: int, markers: dict[int, str], background: str = "A") -> str:
    return "".join(markers.get(i, background) for i in range(length))


def sigma_GT(word: str) -> str:
    return "".join({"G": "T", "T": "G"}.get(c, c) for c in word)


def project(word: str, X: str) -> str:
    return "".join(c if c in X else "*" for c in word)


# ---------------------------------------------------------------------------
# [A] channel algebra and projected channel
# ---------------------------------------------------------------------------

def channel(a: str, b: str) -> Fraction:
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def block_A() -> None:
    letters = ALPHABET
    for a in letters:
        check(sum(channel(a, b) for b in letters) == 1, "[A] channel rows sum to 1")
        for b in letters:
            check(channel(a, b) == channel(b, a), "[A] channel symmetric")
            check(channel(a, b) == (Fraction(14, 15) if a == b else Fraction(0))
                  + Fraction(1, 60), "[A] K = 14/15 I + 1/60 J")
    # inverse M = 15/14 I - 1/56 J, checked on both sides
    inv = lambda a, b: Fraction(59, 56) if a == b else Fraction(-1, 56)
    for a in letters:
        for b in letters:
            check(sum(channel(a, c) * inv(c, b) for c in letters) == (1 if a == b else 0),
                  "[A] K M = I")
            check(sum(inv(a, c) * channel(c, b) for c in letters) == (1 if a == b else 0),
                  "[A] M K = I")
    # permutation invariance of K
    perms = 0
    for perm in product(letters, repeat=4):
        if len(set(perm)) != 4:
            continue
        perms += 1
        sig = dict(zip(letters, perm))
        for a in letters:
            for b in letters:
                check(channel(sig[a], sig[b]) == channel(a, b),
                      "[A] K(sigma a, sigma b) = K(a, b)")
    check(perms == 24, "[A] all 24 letter permutations tested")
    # projected channel X = {A,C}, sigma = (G T)
    X = "AC"
    sig = {"A": "A", "C": "C", "G": "T", "T": "G"}
    for a in letters:
        check(project(sig[a], X) == project(a, X),
              "[A] sigma fixes X and the complement")

    def P(c: str, s: str) -> Fraction:
        return sum(channel(c, y) for y in letters if project(y, X) == s)

    for c in letters:
        for s in X + "*":
            check(P(sig[c], s) == P(c, s), "[A] projected channel P(sigma c, s) = P(c, s)")
    # the projected channel is constant on the complement (the note's check
    # `... or True` is vacuous; this one can fail)
    for c in "GT":
        for c2 in "GT":
            for s in X + "*":
                check(P(c, s) == P(c2, s), "[A] P is constant on the complement")
    # and it does retain the letter inside X
    check(P("A", "A") == Fraction(19, 20) and P("G", "A") == Fraction(1, 60),
          "[A] P(A,A) != P(G,A)")
    check(P("A", "A") != P("C", "A"), "[A] the X letter is retained")

    # the channel is the 5% substitution channel: off-diagonal mass 1/20
    check(sum(channel("A", b) for b in letters if b != "A") == Fraction(1, 20),
          "[A] total substitution probability 1/20")


# ---------------------------------------------------------------------------
# [B] exact projected read laws at h = L (the slice)
# ---------------------------------------------------------------------------

def read_law(S: str, L: int) -> dict[str, Fraction]:
    h = len(S)
    law: dict[str, Fraction] = {}
    for y in product(ALPHABET, repeat=L):
        y = "".join(y)
        acc = Fraction(0)
        for r in range(h):
            w = Fraction(1)
            for i in range(L):
                w *= channel(S[(r + i) % h], y[i])
            acc += w
        law[y] = acc / h
    return law


def projected_law(law: dict[str, Fraction], X: str) -> dict[str, Fraction]:
    out: dict[str, Fraction] = {}
    for y, p in law.items():
        s = project(y, X)
        out[s] = out.get(s, Fraction(0)) + p
    return out


def block_B() -> None:
    X = "AC"
    for L in (2, 3):
        for tup in product(ALPHABET, repeat=L):
            S = "".join(tup)
            T = sigma_GT(S)
            law_S = read_law(S, L)
            law_T = read_law(T, L)
            check(sum(law_S.values()) == 1, "[B] q_S is a probability law")
            check(projected_law(law_S, X) == projected_law(law_T, X),
                  "[B] projected read laws agree under S and sigma S (h = L)")
            if not same_rotation_class(S, T):
                check(law_S != law_T,
                      "[B] unprojected laws differ for distinct classes (h = L)")
    # a few length-4 truths
    for S in ("ACGT", "AAGG", "ACAC", "AGGG"):
        if not is_primitive(S):
            continue
        T = sigma_GT(S)
        check(projected_law(read_law(S, 4), X) == projected_law(read_law(T, 4), X),
              "[B] projected read laws agree at L = 4")


# ---------------------------------------------------------------------------
# [C] the four-marker reversal family at m = 182
# ---------------------------------------------------------------------------

def marker4(m: int) -> str:
    return marker_word(11 * m, {0: "C", m: "C", 4 * m: "C", 10 * m: "C"})


def block_C() -> None:
    m = 182
    S = marker4(m)
    T = S[::-1]
    L = len(S)
    check(L == 11 * m == 2002, "[C] L = 11m")
    check(Counter(S) == Counter({"A": L - 4, "C": 4}), "[C] counts")
    check(is_primitive(S) and is_primitive(T), "[C] primitive")
    check(not same_rotation_class(S, T), "[C] distinct classes")
    check(max_cyclic_run(S, "A") == 6 * m - 1, "[C] longest A-run 6m-1")
    ks = kstar_run(S)
    check(ks == 1091, "[C] k* = 1091 by the run formula")
    check(ks == kstar_run(T), "[C] k*(S) = k*(T)")
    # the definition at the boundary k* and k*-1
    check(len(spectrum(S, ks)) == L, "[C] L distinct k*-windows")
    check(len(spectrum(S, ks - 1)) < L, "[C] k*-1 windows are not distinct")
    check(r1_nonloop_multiplicity(S) == 4, "[C] R1 non-loop multiplicity 4")
    check(r1_nonloop_distinct(S) == 1, "[C] R1 has one distinct non-loop edge")
    check(min(spectrum(S, 9).values()) >= 2, "[C] no unique 9-mer")
    check(max_cyclic_run(S, "G") == 0, "[C] no G")
    counts = sorted(Counter(S).values())
    check(all(c not in (1, 2, 3) for c in counts), "[C] no letter count in 1,2,3")
    for p in divisors(L):
        if 2 * p * p <= L:
            check(period_defect(S, p) >= 2, "[C] period defect >= 2")
    for k in range(1, m + 1):
        check(spectrum(S, k) == spectrum(T, k), "[C] D_k(S) = D_k(T), k <= m")
    check(spectrum(S, L) != spectrum(T, L), "[C] D_L differs (distinct classes)")


# ---------------------------------------------------------------------------
# [D] the twelve-marker projection family
# ---------------------------------------------------------------------------

LABELS = "CGCTGTCGTCTG"


def marker12(m: int) -> str:
    return marker_word(12 * m, {j * m: LABELS[j] for j in range(12)})


def block_D() -> None:
    check(len(LABELS) == 12, "[D] twelve slots")
    check(Counter(LABELS) == Counter({"C": 4, "G": 4, "T": 4}), "[D] 4 each of C,G,T")
    # label aperiodicity (any period has a divisor period)
    check(all(LABELS != LABELS[p:] + LABELS[:p] for p in (1, 2, 3, 4, 6)),
          "[D] label sequence aperiodic")
    swapped = sigma_GT(LABELS)
    check(all(swapped != swapped[p:] + swapped[:p] for p in (1, 2, 3, 4, 6)),
          "[D] swapped label sequence aperiodic")
    Cslots = {j for j in range(12) if LABELS[j] == "C"}
    check(Cslots == {0, 2, 6, 9}, "[D] C-slots {0,2,6,9}")
    gaps = [(sorted(Cslots)[(i + 1) % 4] - sorted(Cslots)[i]) % 12 for i in range(4)]
    check(gaps == [2, 4, 3, 3], "[D] C-gaps (2,4,3,3)")
    check(all(gaps != gaps[p:] + gaps[:p] for p in (1, 2, 3)),
          "[D] C-gap cycle aperiodic")
    # the primitivity repair: the gap argument only gives j = 0 mod 4; the
    # missing step is j in C-slots
    for j in (4, 8):
        check({(s + j) % 12 for s in Cslots} != Cslots,
              "[D] shift j=4,8 does not preserve the C-slots")
        check(j not in Cslots, "[D] shift j=4,8 is not a C-slot")
    for m in (34, 35, 182):
        S = marker12(m)
        T = sigma_GT(S)
        L = 12 * m
        check(L == 12 * m, "[D] L = 12m")
        check(Counter(S) == Counter({"A": L - 12, "C": 4, "G": 4, "T": 4}),
              "[D] counts")
        check(is_primitive(S) and is_primitive(T), "[D] primitive")
        check(not same_rotation_class(S, T), "[D] distinct classes")
        check(Counter(windows(S, 15))["A" * 15] >= 4,
              "[D] A^15 occurs at least four times, so k* >= 16")
        check(len(spectrum(S, 15)) < L, "[D] 15-windows are not distinct")
        if m == 34:
            ks = kstar_run(S)
            check(ks >= 16, "[D] direct k* >= 16 at m = 34")
            check(ks == kstar_run(T), "[D] k*(S) = k*(T) at m = 34")
            check(len(spectrum(S, ks)) == L and len(spectrum(S, ks - 1)) < L,
                  "[D] k* boundary against the window-set definition")
        check(r1_nonloop_multiplicity(S) == 12, "[D] R1 multiplicity 12")
        check(r1_nonloop_multiplicity(T) == 12, "[D] R1 multiplicity 12 for T")
        check(r1_nonloop_distinct(S) == 3,
              "[D] three distinct non-loop out-edges (R1 fails under both readings)")
        check(min(spectrum(S, 9).values()) >= 4, "[D] every 9-mer at least 4 times")
        check(max_cyclic_run(S, "G") == 1, "[D] longest G-run 1")
        check(1 < (L + 7) // 8, "[D] 1 < ceil(L/8)")
        for p in divisors(L):
            if 2 * p * p <= L:
                check(period_defect(S, p) >= 12,
                      "[D] exact period defect >= 12 (NP1-home reading)")
        check(project(S, "AC") == project(T, "AC"), "[D] A/C projection identity")
        d = 3 * m
        gg_S = sum(1 for i in range(L) if S[i] == "G" and S[(i + d) % L] == "G")
        gg_T = sum(1 for i in range(L) if T[i] == "G" and T[(i + d) % L] == "G")
        check((gg_S, gg_T) == (2, 1), "[D] labelled G/G count at lag 3m separates")
        # the audited note's parenthetical gap sequences are not the actual
        # ones: S has G-slots {1,4,7,11} and sigma S (the T-slots) {3,5,8,10}
        Gslots = sorted(j for j in range(12) if LABELS[j] == "G")
        Tslots = sorted(j for j in range(12) if LABELS[j] == "T")
        Ggaps = [(Gslots[(i + 1) % 4] - Gslots[i]) % 12 for i in range(4)]
        Tgaps = [(Tslots[(i + 1) % 4] - Tslots[i]) % 12 for i in range(4)]
        check(Ggaps == [3, 3, 4, 2], "[D] G-gaps of S are (3,3,4,2)")
        check(Tgaps == [2, 3, 2, 5], "[D] G-gaps of sigma S are (2,3,2,5)")
        check((Ggaps, Tgaps) != ([3, 3, 3, 3], [2, 3, 3, 4]),
              "[D] the audited note's gap parenthetical (3,3,3,3)/(2,3,3,4) is false")


# ---------------------------------------------------------------------------
# [E] the run formula against the window-set definition
# ---------------------------------------------------------------------------

def block_E() -> None:
    for L in range(2, 11):
        for tup in product("AC", repeat=L):
            w = "".join(tup)
            if not is_primitive(w):
                continue
            check(kstar_run(w) == kstar_window(w),
                  "[E] run formula = window-set definition")


# ---------------------------------------------------------------------------
# [F] the total-variation counterexample for Lemma 5.1
# ---------------------------------------------------------------------------

def block_F() -> None:
    v = 3
    N = 2 ** v
    d, dp = "d", "d'"          # the common true spectrum and a wrong vector
    law_S: dict[tuple[str, int], Fraction] = {}
    law_T: dict[tuple[str, int], Fraction] = {}
    for c in range(N):
        atom_S = (dp if c == 0 else d, c)
        law_S[atom_S] = law_S.get(atom_S, Fraction(0)) + Fraction(1, N)
        atom_T = (d, c) if c == 0 else ((dp, c) if c == 1 else (d, c))
        law_T[atom_T] = law_T.get(atom_T, Fraction(0)) + Fraction(1, N)
    err_S = sum(p for (dh, _), p in law_S.items() if dh != d)
    err_T = sum(p for (dh, _), p in law_T.items() if dh != d)
    check(err_S == Fraction(1, N) and err_T == Fraction(1, N),
          "[F] both estimates err with probability 2^-v")
    keys = set(law_S) | set(law_T)
    tv = Fraction(1, 2) * sum(abs(law_S.get(k, Fraction(0)) - law_T.get(k, Fraction(0)))
                             for k in keys)
    check(tv == Fraction(2, N), "[F] TV = 2^{1-v}")
    check(tv > Fraction(1, N), "[F] TV > 2^-v (Lemma 5.1's first claim is false)")
    # with Dhat independent of the coins the TV is at most 2^-v: take an
    # error only under S
    law_S2 = {}
    law_T2 = {}
    for c in range(N):
        law_S2[(d, c)] = Fraction(N - 1, N) * Fraction(1, N)
        law_S2[(dp, c)] = Fraction(1, N) * Fraction(1, N)
        law_T2[(d, c)] = Fraction(1, N)
    keys2 = set(law_S2) | set(law_T2)
    tv2 = Fraction(1, 2) * sum(abs(law_S2.get(k, Fraction(0)) - law_T2.get(k, Fraction(0)))
                              for k in keys2)
    check(tv2 == Fraction(1, N), "[F] deterministic Dhat gives TV <= 2^-v (attained)")
    # the success bound survives with the corrected TV
    for u in (3, 4, 5):
        for vv in (2, 3, 4, 5):
            check(Fraction(1, 2) + Fraction(1, 2 ** vv) < 1 - Fraction(1, 2 ** u),
                  "[F] 1/2 + 2^-v < 1 - 2^-u")
    check(Fraction(1, 2) + Fraction(2, N) / 2 == Fraction(1, 2) + Fraction(1, N),
          "[F] min success <= (1 + TV)/2 = 1/2 + 2^-v")


# ---------------------------------------------------------------------------
# [G] orientation facts
# ---------------------------------------------------------------------------

def lag_profile(word: str, d: int) -> Counter:
    L = len(word)
    return Counter((word[i], word[(i + d) % L]) for i in range(L))


def block_G() -> None:
    y = "AACCAGTAACGTAGCT"
    sy = sigma_GT(y)
    for d in (1, 2, 3, 5):
        prof = lag_profile(y, d)
        prof_r = lag_profile(y[::-1], d)
        val = prof[("A", "C")] - prof[("C", "A")]
        val_r = prof_r[("A", "C")] - prof_r[("C", "A")]
        check(val_r == -val, "[G] labelled A/C asymmetry negated by reversal")
        prof_s = lag_profile(sy, d)
        check(prof_s[("A", "C")] - prof_s[("C", "A")] == val,
              "[G] labelled A/C asymmetry fixed by (G T)")
        pp = lag_profile(project(y, "AC"), d)
        for a in "AC":
            for b in "AC":
                check(prof[(a, b)] == pp[(a, b)],
                      "[G] A/C pair counts read off the projection")


# ---------------------------------------------------------------------------
# [H] exact rational brackets for ln 2 and e^2
# ---------------------------------------------------------------------------

def block_H() -> None:
    # ln 2 = 2 atanh(1/3) = 2 sum_{k>=0} (1/3)^{2k+1}/(2k+1)
    N = 10
    s = Fraction(0)
    for k in range(N + 1):
        s += Fraction(1, 2 * k + 1) * Fraction(1, 3) ** (2 * k + 1)
    lower = 2 * s
    tail = 2 * Fraction(1, 2 * N + 3) * Fraction(1, 3) ** (2 * N + 3) * Fraction(9, 8)
    upper = lower + tail
    check(Fraction(69, 100) < lower, "[H] ln 2 > 69/100")
    check(upper < Fraction(7, 10), "[H] ln 2 < 7/10")
    check(3 * lower > 2, "[H] ln 8 > 2, so ln L >= 2 for L >= 8")
    # e^2 = sum 2^n/n!
    M = 20
    e2 = sum(Fraction(2 ** n, factorial(n)) for n in range(M + 1))
    tail2 = Fraction(2 ** (M + 1), factorial(M + 1)) / (1 - Fraction(2, M + 2))
    check(e2 + tail2 < 10, "[H] e^2 < 10")


# ---------------------------------------------------------------------------

def main() -> int:
    block_A()
    print("[ok] [A] channel algebra and projected channel")
    block_B()
    print("[ok] [B] exact projected read laws at h = L")
    block_C()
    print("[ok] [C] four-marker family at m = 182")
    block_D()
    print("[ok] [D] twelve-marker family at m = 34, 35, 182")
    block_E()
    print("[ok] [E] k* run formula against the window-set definition")
    block_F()
    print("[ok] [F] total-variation counterexample for Lemma 5.1")
    block_G()
    print("[ok] [G] orientation facts")
    block_H()
    print("[ok] [H] exact ln 2 and e^2 brackets")
    print("OK: all x10-k16 audit checks passed (%d checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
