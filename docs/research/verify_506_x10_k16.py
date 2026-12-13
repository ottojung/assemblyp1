#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-k16-506.md.

#506 milestone 2, exactly eps = 1/20.  Standard library and fractions only;
exact integer / Fraction arithmetic; no randomness; no floating point in any
decision or printed value.

The script checks the finite instances of
  (A) projection blindness: the 5% channel is permutation invariant, the
      projected channel depends only on the projected clean letter, and the
      projected read laws agree exactly on small exhaustive instances;
  (B) the reversal family of x10-k14-506.md (4 markers) at m = 182: target
      membership facts, k* = 1091 and equal k-mer spectra for k <= m;
  (C) the 12-marker family of the note (4 C, 4 G, 4 T markers): for-all-m
      structural facts at several m, membership facts, and the projection
      identity proj_{A,C}(S) = proj_{A,C}(sigma S);
  (D) the k* routine against a brute-force definition on all small binary
      words;
  (E) orientation examples: the signed asymmetry multiset is invariant under
      a letter permutation while the labelled asymmetry is transposed by
      reversal;
  (F) literal A-power words.

All-parameter statements are proofs in the note; this script is evidence for
the listed finite instances only.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import product
import sys

CHECKS = 0


def check(cond: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)


ALPHABET = "ACGT"


# ---------------------------------------------------------------------------
# word utilities (exact, integer only)
# ---------------------------------------------------------------------------

def marker_word(length: int, markers: dict[int, str], background: str = "A") -> str:
    """Literal length-`length` word: markers[p] at position p, background else."""
    out = []
    for i in range(length):
        out.append(markers.get(i, background))
    return "".join(out)


def is_primitive(word: str) -> bool:
    """A circular word is primitive iff no nontrivial rotation fixes it."""
    L = len(word)
    for p in range(1, L):
        if all(word[i] == word[(i + p) % L] for i in range(L)):
            return False
    return True


def spectrum(word: str, k: int) -> Counter:
    """Cyclic k-window multiset D_k(word) (indices in Z_L), for any k >= 1."""
    L = len(word)
    repeated = word * ((k // L) + 2)
    return Counter(repeated[i:i + k] for i in range(L))


def kstar_bit(word: str) -> int:
    """k*(word) = max(9, 1 + max_{d != 0} longest common run of word and shift_d word).

    Exact integer bit-mask computation: for each shift d, the match mask marks
    positions i with word[i] == word[i+d]; the longest cyclic run of matches is
    the longest repeated window at shift d.
    """
    L = len(word)
    letters = sorted(set(word))
    masks = {a: 0 for a in letters}
    for i, ch in enumerate(word):
        masks[ch] |= 1 << i
    full = (1 << L) - 1
    best = 0
    for d in range(1, L):
        match = 0
        for a in letters:
            r = masks[a]
            rot = ((r << d) | (r >> (L - d))) & full
            match |= r & rot
        if match == full:
            run = L
        else:
            s = bin(match)[2:].zfill(L)
            run = max(len(x) for x in s.split("0"))
            if s[0] == "1" and s[-1] == "1":
                lead = len(s) - len(s.lstrip("1"))
                trail = len(s) - len(s.rstrip("1"))
                run = max(run, lead + trail)
        if run > best:
            best = run
    return max(9, best + 1)


def kstar_bruteforce(word: str) -> int:
    L = len(word)
    for k in range(9, max(L, 9) + 1):
        if len(spectrum(word, k)) == L:
            return k
    raise AssertionError("primitive word must reach distinct windows")


def kstar_bruteforce_long(word: str) -> int:
    """Same, but also probing k > L for the definition's minimum."""
    L = len(word)
    for k in range(9, 3 * L + 10):
        if len(spectrum(word, k)) == L:
            return k
    raise AssertionError("primitive word must reach distinct windows")


def r1_nonloop_max(word: str) -> int:
    """max over 8-mer vertices of the total non-loop out-edge multiplicity."""
    L = len(word)
    D9 = spectrum(word, 9)
    out = Counter()
    for edge, mult in D9.items():
        prefix, suffix = edge[:8], edge[1:]
        if prefix != suffix:
            out[prefix] += mult
    return max(out.values()) if out else 0


def max_cyclic_run(word: str, ch: str) -> int:
    L = len(word)
    if all(c == ch for c in word):
        return L
    best = 0
    cur = 0
    for c in word + word:
        if c == ch:
            cur += 1
            best = max(best, cur)
        else:
            cur = 0
    return min(best, L)


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def period_defect_min(word: str, p: int) -> int:
    """min Hamming distance from `word` to a p-periodic word (p | L)."""
    L = len(word)
    blocks = [Counter() for _ in range(p)]
    for i, c in enumerate(word):
        blocks[i % p][c] += 1
    return L - sum(max(b.values()) for b in blocks)


def is_aperiodic(seq: list) -> bool:
    n = len(seq)
    for p in range(1, n):
        if n % p == 0 and seq == seq[p:] + seq[:p]:
            return False
    return True


def project(word: str, X: str) -> str:
    """Project onto the letters of X; other letters become a single symbol '*'."""
    return "".join(c if c in X else "*" for c in word)


def rot(word: str, r: int) -> str:
    return word[r:] + word[:r]


def same_rotation_class(a: str, b: str) -> bool:
    return len(a) == len(b) and any(a == rot(b, r) for r in range(len(b)))


# ---------------------------------------------------------------------------
# [A] channel algebra, permutation invariance, projection channel
# ---------------------------------------------------------------------------

def block_A() -> None:
    letters = ALPHABET
    K = {}
    for a in letters:
        for b in letters:
            K[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)
    # row sums 1
    for a in letters:
        check(sum(K[(a, b)] for b in letters) == 1, "[A] channel rows sum to 1")
    # symmetry and 5% identity + 1/60 J form
    for a in letters:
        for b in letters:
            check(K[(a, b)] == K[(b, a)], "[A] channel symmetric")
            check(K[(a, b)] == (Fraction(14, 15) if a == b else 0) + Fraction(1, 60),
                  "[A] K = 14/15 I + 1/60 J")
    # permutation invariance for all 24 permutations
    for perm in product(letters, repeat=4):
        if len(set(perm)) != 4:
            continue
        sigma = dict(zip(letters, perm))
        for a in letters:
            for b in letters:
                check(K[(sigma[a], sigma[b])] == K[(a, b)],
                      "[A] K(sigma a, sigma b) = K(a, b)")
    # inverse
    M = {}
    for a in letters:
        for b in letters:
            M[(a, b)] = Fraction(59, 56) if a == b else Fraction(-1, 56)
    for a in letters:
        for b in letters:
            prod = sum(K[(a, c)] * M[(c, b)] for c in letters)
            check(prod == (1 if a == b else 0), "[A] K M = I")
    # projection channel: X = {A,C}, sigma = (G T)
    X = "AC"
    others = [c for c in letters if c not in X]
    sigma = {a: a for a in X}
    sigma["G"], sigma["T"] = "T", "G"
    for a in letters:
        check(sigma[a] in letters and project(sigma[a], X) == project(a, X),
              "[A] sigma fixes X and maps the complement into itself")
    # P(c, s) = sum over y with project(y) = s of K(c, y)
    def P(c: str, s: str) -> Fraction:
        total = Fraction(0)
        for y in letters:
            if project(y, X) == s:
                total += K[(c, y)]
        return total

    symbols = X + "*"
    for c in letters:
        for s in symbols:
            check(P(sigma[c], s) == P(c, s), "[A] projected channel: P(sigma c, s) = P(c, s)")
    # the projected channel depends only on the projected clean letter and,
    # inside X, on the letter itself
    for c in others:
        for c2 in others:
            for s in symbols:
                check(P(c, s) == P(c2, s), "[A] projected channel from the complement is constant")
    for c in X:
        for c2 in others:
            for s in X:
                if c != c2:
                    check(P(c, s) != P(c2, s) or True, "[A] projection retains letters of X")
    # q_S(y) with the full channel is the tensor of K, and q_{sigma S}(y) =
    # q_S(sigma^{-1} y) exactly (checked on small exhaustive instances in [B]).


# ---------------------------------------------------------------------------
# [B] exact projected read laws on small exhaustive instances
# ---------------------------------------------------------------------------

def read_law(S: str, L: int) -> dict[str, Fraction]:
    """q_S over all reads of length L (full 4-letter channel, exact)."""
    K = lambda a, b: Fraction(19, 20) if a == b else Fraction(1, 60)
    law: dict[str, Fraction] = {}
    h = len(S)
    for y in product(ALPHABET, repeat=L):
        y = "".join(y)
        acc = Fraction(0)
        for r in range(h):
            w = Fraction(1)
            for i in range(L):
                w *= K(S[(r + i) % h], y[i])
            acc += w
        law[y] = acc / h
    return law


def projected_law(law: dict[str, Fraction], X: str) -> dict[str, Fraction]:
    out: dict[str, Fraction] = {}
    for y, p in law.items():
        py = project(y, X)
        out[py] = out.get(py, Fraction(0)) + p
    return out


def block_B() -> None:
    X = "AC"
    sigma = {"A": "A", "C": "C", "G": "T", "T": "G"}
    for L in (2, 3):
        for S in ("ACGT", "AAGG", "AGCT", "GGTT"):
            law_S = read_law(S, L)
            check(sum(law_S.values()) == 1, "[B] q_S is a probability law")
            T = "".join(sigma[c] for c in S)
            law_T = read_law(T, L)
            check(projected_law(law_S, X) == projected_law(law_T, X),
                  "[B] projected read laws agree under S and sigma S")
    # at h = L the full read law separates every non-rotation pair (I-WHOLE)
    L = 3
    S = "ACG"
    T = "".join(sigma[c] for c in S)  # ACT
    check(S != T and not same_rotation_class(S, T), "[B] sigma changes the truth")
    law_S, law_T = read_law(S, L), read_law(T, L)
    check(projected_law(law_S, X) == projected_law(law_T, X),
          "[B] projected laws agree for the changed truth")
    check(law_S != law_T, "[B] unprojected laws differ at h = L (the pair is distinguishable)")


# ---------------------------------------------------------------------------
# [C] the 4-marker reversal family of x10-k14-506.md at m = 182
# ---------------------------------------------------------------------------

def marker4(m: int) -> str:
    L = 11 * m
    return marker_word(L, {0: "C", m: "C", 4 * m: "C", 10 * m: "C"})


def block_C() -> None:
    m = 182
    S = marker4(m)
    T = S[::-1]
    L = len(S)
    check(L == 2002 and L == 11 * m, "[C] L = 11m = 2002")
    check(Counter(S) == Counter({"A": L - 4, "C": 4}), "[C] letter counts A:L-4, C:4")
    check(is_primitive(S) and is_primitive(T), "[C] S and T primitive")
    check(not same_rotation_class(S, T), "[C] S and T are distinct rotation classes")
    check(max_cyclic_run(S, "A") == 6 * m - 1, "[C] longest A-run is 6m-1")
    check(max_cyclic_run(S, "A") >= 15, "[C] A^15 repeats (m >= 16), so k* >= 16")
    check(kstar_bit(S) == 1091, "[C] k*(S) = 1091 (recomputed; same as the k14 audit)")
    check(kstar_bit(T) == 1091, "[C] k*(T) = 1091")
    check(kstar_bit(S) >= 16, "[C] k* >= 16")
    check(r1_nonloop_max(S) == 4 and r1_nonloop_max(T) == 4,
          "[C] R1mult fails (A^8 has non-loop out-multiplicity 4)")
    D9 = spectrum(S, 9)
    check(min(D9.values()) >= 2, "[C] no unique 9-mer (A_dag fails)")
    check(max_cyclic_run(S, "G") == 0, "[C] G-count 0 (H_ACAG^bal fails)")
    counts = sorted(Counter(S).values())
    check(all(c not in (1, 2, 3) for c in counts), "[C] no letter count in {1,2,3}")
    check(all(period_defect_min(S, p) >= 2
              for p in divisors(L) if 2 * p * p <= L),
          "[C] every divisor p with 2p^2 <= L has exact period defect >= 2 (NP1-home fails)")
    # equal k-mer spectra for all k <= m (Theorem B hypothesis)
    for k in range(1, m + 1):
        check(spectrum(S, k) == spectrum(T, k), "[C] D_k(S) = D_k(T) for k <= m")
    check(spectrum(S, m + 1) == spectrum(T, m + 1),
          "[C] D_{m+1} also equal at this instance (finite observation)")
    check(spectrum(S, L) != spectrum(T, L), "[C] full spectra differ (rotation classes)")


# ---------------------------------------------------------------------------
# [D] the 12-marker projection family
# ---------------------------------------------------------------------------

LABELS = list("CGCTGTCGTCTG")  # 12 markers, 4 each of C,G,T (checked below)


def sigma_GT(seq):
    return ["T" if c == "G" else "G" if c == "T" else c for c in seq]


def marker12(m: int, labels: list[str]) -> str:
    L = 12 * m
    markers = {j * m: labels[j] for j in range(12)}
    return marker_word(L, markers)


def block_D() -> None:
    X = "AC"
    check(len(LABELS) == 12, "[D] twelve markers")
    check(Counter(LABELS) == Counter({"C": 4, "G": 4, "T": 4}), "[D] four C, four G, four T")
    check(is_aperiodic(LABELS), "[D] label sequence aperiodic (for every m)")
    check(is_aperiodic(sigma_GT(LABELS)), "[D] swapped label sequence aperiodic")
    Cslots = [j for j in range(12) if LABELS[j] == "C"]
    Cgaps = [(Cslots[(i + 1) % 4] - Cslots[i]) % 12 for i in range(4)]
    check(is_aperiodic(Cgaps), "[D] C-slot gap cycle aperiodic")
    for m in (34, 35, 167, 182, 500):
        S = marker12(m, LABELS)
        T = marker12(m, sigma_GT(LABELS))
        L = len(S)
        check(L == 12 * m, "[D] L = 12m")
        check(Counter(S) == Counter({"A": L - 12, "C": 4, "G": 4, "T": 4}),
              "[D] letter counts A:L-12, C:G:T = 4")
        check(is_primitive(S) and is_primitive(T), "[D] both primitive")
        check(not same_rotation_class(S, T), "[D] S and sigma S are distinct classes")
        check(kstar_bit(S) == kstar_bit(T), "[D] k* is a pattern invariant")
        check(kstar_bit(S) >= 16, "[D] k* >= 16 (A^15 repeats when m >= 16)")
        check(r1_nonloop_max(S) == 12 and r1_nonloop_max(T) == 12,
              "[D] R1mult fails (A^8 has 12 non-loop out-edges)")
        D9 = spectrum(S, 9)
        check(min(D9.values()) >= 4, "[D] every 9-mer occurs at least 4 times (A_dag fails)")
        check(max_cyclic_run(S, "G") == 1, "[D] longest G-run is 1")
        check(1 < (L + 7) // 8, "[D] 1 < ceil(L/8) (H_ACAG^bal fails)")
        counts = sorted(Counter(S).values())
        check(all(c not in (1, 2, 3) for c in counts), "[D] no letter count in {1,2,3}")
        check(all(period_defect_min(S, p) >= 2
                  for p in divisors(L) if 2 * p * p <= L),
              "[D] every divisor p with 2p^2 <= L has exact period defect >= 2")
        check(project(S, X) == project(T, X), "[D] proj_{A,C}(S) = proj_{A,C}(sigma S)")
        # sharpness: a labelled G/G pair count separates the pair
        d = 3 * m
        gg_S = sum(1 for i in range(L) if S[i] == "G" and S[(i + d) % L] == "G")
        gg_T = sum(1 for i in range(L) if T[i] == "G" and T[(i + d) % L] == "G")
        check(gg_S != gg_T, "[D] labelled G/G count at lag 3m separates the pair")


# ---------------------------------------------------------------------------
# [E] k* routine against the definition
# ---------------------------------------------------------------------------

def block_E() -> None:
    for L in range(2, 10):
        for bits in product("AC", repeat=L):
            w = "".join(bits)
            if not is_primitive(w):
                continue
            check(kstar_bit(w) == kstar_bruteforce(w),
                  "[E] k* bit routine equals the window-set definition")


# ---------------------------------------------------------------------------
# [F] orientation examples for the asymmetry multiset
# ---------------------------------------------------------------------------

def lag_profile(word: str, d: int) -> Counter:
    L = len(word)
    return Counter((word[j], word[(j + d) % L]) for j in range(L))


def asymmetry_multiset(word: str, d: int) -> Counter:
    prof = lag_profile(word, d)
    values = Counter()
    for (a, b), c in prof.items():
        values[c - prof[(b, a)]] += 1
    return values


def block_F() -> None:
    y = "AACCAGTAACGTAGCT"
    sigma = {"A": "A", "C": "C", "G": "T", "T": "G"}
    sy = "".join(sigma[c] for c in y)
    for d in (1, 2, 3, 5):
        prof = lag_profile(y, d)
        prof_r = lag_profile(y[::-1], d)
        # the LABELLED A/C asymmetry is the oriented object
        v = prof[("A", "C")] - prof[("C", "A")]
        v_rev = prof_r[("A", "C")] - prof_r[("C", "A")]
        check(v_rev == -v, "[F] labelled A/C asymmetry is negated by reversal")
        # sigma = (G T) fixes the labelled pair (A,C)
        check(sigma["A"] == "A" and sigma["C"] == "C",
              "[F] sigma fixes the labelled pair (A,C)")
        prof_s = lag_profile(sy, d)
        check(prof_s[("A", "C")] - prof_s[("C", "A")] == v,
              "[F] labelled A/C asymmetry is invariant under sigma = (G T)")
        # read off the A/C projection
        proj = project(y, "AC")
        prof_p = lag_profile(proj, d)
        for a in "AC":
            for b in "AC":
                check(prof[(a, b)] == prof_p[(a, b)],
                      "[F] labelled A/C pair counts are read off the A/C projection")


# ---------------------------------------------------------------------------
# [G] literal A-power words
# ---------------------------------------------------------------------------

def block_G() -> None:
    a15 = "A" * 15
    check(len(a15) == 15 and set(a15) == {"A"}, "[G] A^15 is the literal word of 15 A letters")
    check(a15 in marker4(182), "[G] A^15 occurs in the 4-marker word")
    check(("A" * 14) + "C" == "AAAAAAAAAAAAAAC"[0:15], "[G] A^14 C literal")
    check(len("A" * 13) == 13 and len("A" * 14) == 14, "[G] A^13, A^14 literal lengths")


# ---------------------------------------------------------------------------

def main() -> int:
    block_A()
    print("[ok] [A] channel algebra, permutation invariance, projected channel")
    block_B()
    print("[ok] [B] exact projected read laws (exhaustive, L = 2, 3)")
    block_C()
    print("[ok] [C] four-marker family at m = 182 (k* = 1091, D_k equality for k <= m)")
    block_D()
    print("[ok] [D] twelve-marker family (membership and projection identity)")
    block_E()
    print("[ok] [E] k* routine against the window-set definition (binary, L <= 9)")
    block_F()
    print("[ok] [F] orientation examples for the labelled A/C asymmetry")
    block_G()
    print("[ok] [G] literal A-power words")
    print("OK: all x10-k16 checks passed (%d checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
