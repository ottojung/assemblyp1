#!/usr/bin/env python3
"""Independent exact verifier for the audit of the Lean refutation of Lemma CV.

Audited material: `AssemblyP1/Noisy5BLGuardRandom.lean` and
`docs/research/lean-506-guard-random.md` on
`origin/research/506-s50-leanguard2-20261213` at `e8b209de`, against Lemma CV of
`docs/research/full-read-bl-guard-strong-506.md` and its audit.

This script shares no code with `verify_506_guard_random.py`.  It uses only the
standard library and `fractions.Fraction`; every decision is exact integer /
rational arithmetic, with no randomness and no floating point.

Checks:

* [A] the counterexample `S = A^13 C^14`, `h = 27`, `L = 18`, `a = A`:
  `Var_t(C_A) = 34/3`, `Var(X_A) = 18787/1800`, and
  `(196/225)(34/3) = 6664/675 > 243/50 = (27/100)18`;
* [B] scope: `S` is primitive, `h >= L`, `L < h < 2L`, and the own-length
  `L`-spectrum fibre of `S` is a single rotation class (so `S` is in the
  merged note's promise class `C_506(18)`, exactly the class in which Lemma CV
  is stated); the fibre check is the exact finite statement: the 27 windows are
  distinct and each has exactly one possible successor, forming one 27-cycle;
* [C] the hypergeometric formula `L p (1-p)(h-L)/(h-1)` quoted as `(I-VAR)` is a
  different quantity (`14/9`, not `34/3`): it is the uniform-`L`-subset
  variance, not the contiguous-window variance;
* [D] the exact variance identity and the correct replacement
  `Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var_t(C_a)`
  `<= 171L/3600 + (49/225) L^2`, checked against full enumeration on small
  instances, with the sharpness family `A^m C^m` approaching `L^2/4`.
"""

from fractions import Fraction as F

EPS = F(1, 20)


def base(x, y):
    return 1 - EPS if x == y else EPS / 3


def window(S, t, L):
    return [S[(t + j) % len(S)] for j in range(L)]


def var_c(S, L, a):
    h = len(S)
    C = [window(S, t, L).count(a) for t in range(h)]
    mu = F(sum(C), h)
    return sum((F(c) - mu) ** 2 for c in C) / h, C


def var_x(S, L, a):
    """Exact Var(X_a) through the window decomposition."""
    h = len(S)
    ms = []
    for t in range(h):
        W = window(S, t, L)
        m = sum(base(x, a) for x in W)
        v = sum(base(x, a) * (1 - base(x, a)) for x in W)
        ms.append((m, v))
    EX = sum(m for m, _ in ms) / h
    EX2 = sum(v + m * m for m, v in ms) / h
    return EX2 - EX * EX


def brute_var_x(S, L, a):
    """Var(X_a) by enumerating every noisy read, independent of the window
    decomposition."""
    h = len(S)
    EX = F(0)
    EX2 = F(0)
    for y in _words(L):
        p = F(0)
        for t in range(h):
            q = F(1)
            for j in range(L):
                q *= base(window(S, t, L)[j], y[j])
            p += q
        p /= h
        x = sum(1 for b in y if b == a)
        EX += p * x
        EX2 += p * x * x
    return EX2 - EX * EX


def _words(L):
    out = [()]
    for _ in range(L):
        out = [w + (b,) for w in out for b in range(4)]
    return out


def primitive(T):
    h = len(T)
    return all(any(T[i] != T[i % d] for i in range(h))
               for d in range(1, h) if h % d == 0)


def spectrum_fibre_singleton(S, L):
    """Exact decision for this finite instance: the rotation classes of words
    of length |S| with the same integer L-spectrum.  A word of length h with
    that spectrum is a cyclic sequence of its h window occurrences in which
    consecutive windows overlap in L-1 letters.  If every window type occurs
    once and each has exactly one possible successor, the sequence is forced
    to follow the successor permutation; it is a single rotation class iff
    that permutation is one h-cycle."""
    h = len(S)
    wins = [tuple(window(S, t, L)) for t in range(h)]
    assert len(set(wins)) == h, "a window type repeats"
    succ = {}
    for u in set(wins):
        nxt = [v for v in set(wins) if v[:L - 1] == u[1:]]
        assert len(nxt) == 1, "more than one successor"
        succ[u] = nxt[0]
    seen = set()
    u = wins[0]
    while u not in seen:
        seen.add(u)
        u = succ[u]
    return len(seen) == h


fails = []


def ok(cond, msg):
    print(("[ok] " if cond else "[FAIL] ") + msg)
    if not cond:
        fails.append(msg)


def main():
    # [A] The counterexample.
    S = [0] * 13 + [1] * 14
    L, a = 18, 0
    vc, C = var_c(S, L, a)
    vx = var_x(S, L, a)
    ok(sum(C) == L * 13 == 234 and sum(c * c for c in C) == 2334,
       "[A] sum_t C_A(t) = L*13 = 234 and sum_t C_A(t)^2 = 2334")
    ok(vc == F(34, 3), f"[A] Var_t(C_A) = {vc} = 34/3")
    ok(vx == F(18787, 1800), f"[A] Var(X_A) = {vx} = 18787/1800")
    ok(F(196, 225) * vc == F(6664, 675), "[A] (196/225) Var(C_A) = 6664/675")
    ok(F(6664, 675) > F(243, 50) == F(27, 100) * L,
       "[A] 6664/675 > 243/50 = (27/100) 18, so Var(X_A) > (27/100) L")
    # the h >= 2L instance for guard2 Lemma 3.1(4)
    T = [0] * 18 + [1] * 18
    vct, _ = var_c(T, 18, 0)
    vxt = var_x(T, 18, 0)
    ok(vct == F(163, 6) and vxt == F(130897, 5400) > F(243, 50),
       "[A] S=A^18 C^18, h=36=2L: Var(C_A)=163/6, Var(X_A)=130897/5400 > 243/50")
    # guard2 Lemma 3.1(2)'s lower bound fails for the non-primitive (ACGT)^2
    T2 = [0, 1, 2, 3] * 2
    vx2 = var_x(T2, 4, 0)
    ok(vx2 == F(29, 300) and vx2 - F(19, 100) < F(7, 90) * F(4, 8),
       "[A] S=(ACGT)^2, h=8=2L, L=4: Var(X_A)-19L/400 = -28/300 < (7/90)L/h")

    # [B] Scope: the instance lies in the merged note's class C_506(18).
    ok(primitive(S), "[B] S = A^13 C^14 is primitive")
    ok(L <= len(S) and L < len(S) < 2 * L,
       "[B] h = 27 satisfies L = 18 <= h and L < h < 2L")
    ok(spectrum_fibre_singleton(S, L),
       "[B] own-length 18-spectrum fibre of S is one rotation class, so S in C_506(18)")

    # [C] The hypergeometric formula is a different quantity.
    h = len(S)
    p = F(13, 27)
    hyper = L * p * (1 - p) * F(h - L, h - 1)
    ok(hyper == F(14, 9) and hyper != vc,
       f"[C] hypergeometric L p (1-p)(h-L)/(h-1) = {hyper} != Var_t(C_A) = {vc}")

    # [D] The exact identity and its correct replacement, by full enumeration
    # on small instances, and the sharpness family.
    tested = 0
    for T, LL in [
        ([0, 0, 1, 2], 2), ([0, 1, 1, 2], 3), ([0, 1, 0, 1, 2], 2),
        ([0, 0, 1, 2, 2], 3), ([0, 1, 2, 0, 1, 2], 3), ([0, 1, 2, 3], 2),
    ]:
        hh = len(T)
        for aa in range(4):
            vcc, CC = var_c(T, LL, aa)
            pp = F(sum(CC), hh * LL)
            ident = (F(59 * LL, 3600) + F(112, 3600) * F(LL) * pp
                     + F(196, 225) * vcc)
            bf = brute_var_x(T, LL, aa)
            if bf != ident or bf != var_x(T, LL, aa) or vcc > F(LL * LL, 4):
                ok(False, f"[D] identity or Popoviciu fails on S={T}, L={LL}, a={aa}")
            tested += 1
    ok(True, f"[D] exact identity and Var(C_a) <= L^2/4 on {tested} (S,L,a) instances")
    # Sharpness of the L^2/4 bound: S = A^m C^m.
    Lf = 18
    vals = []
    for m in (18, 200, 2000):
        T = [0] * m + [1] * m
        v, _ = var_c(T, Lf, 0)
        vals.append(v)
    ok(all(vals[i] < vals[i + 1] < F(Lf * Lf, 4) for i in range(len(vals) - 1)),
       "[D] A^m C^m: Var_t(C_A) increases toward L^2/4 (m = 18, 200, 2000)")
    ok(vals[-1] > F(Lf * Lf, 4) - 1,
       f"[D] m = 2000 value {vals[-1]} is within 1 of L^2/4 = {F(Lf*Lf,4)}")

    print("OK: all guard-random audit checks passed" if not fails else "FAILED")
    raise SystemExit(1 if fails else 0)


if __name__ == "__main__":
    main()
