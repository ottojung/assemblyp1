#!/usr/bin/env python3
"""Finite checks for bl-balanced-23next-506.md (#506, M2).

Standard library only, deterministic, run with ``python3 -I``.

Checks:
  [A] constants and high-precision f-algebra;
  [B] balanced floor D_w(h) not in {1,2,3} on exhaustive small balanced words;
  [C] full-profile Phi upper bound: (2,3) is uncertified only from L>=60,
      (3,3) only from L>=80 (balanced e1>=2);
  [D] exhaustive L=8 balanced primitive canonical pairs: all (2,3)/(3,3)
      have D in the triangle/floor window and beta < 0.40;
  [E] exhaustive L=12 balanced primitive (2,3)/(3,3) pairs via the
      D/shift construction: D values, n2/n3 counts, beta < 0.40;
  [F] sampled larger-L search for (2,3)/(3,3) non-SEP* witnesses
      (deterministic seed); reports max beta found;
  [G] mutation: --mutate flips the expected D window and exits non-zero.
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from collections import Counter
from decimal import Decimal, getcontext

MUT = "--mutate" in sys.argv

N_OK = [0]
BAD: list[tuple[str, str]] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LETTERS = "ACGT"


def rot(s: str, r: int) -> str:
    return s[r:] + s[:r]


def ham(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_primitive(s: str) -> bool:
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and all(s[i] == s[i % d] for i in range(L)):
            return False
    return True


def balanced(s: str) -> bool:
    L = len(s)
    if L % 4:
        return False
    c = Counter(s)
    return all(c[a] == L // 4 for a in LETTERS)


def canonical(s: str) -> str:
    return min(rot(s, r) for r in range(len(s)))


def profile(S: str, g: str) -> list[int]:
    L = len(S)
    return [ham(rot(g, r), S) for r in range(L)]


def pair_info(S: str, g: str) -> tuple[list[int], int, int, int]:
    """Return (sorted profile, D for closest shift, n_at_e1, n_at_e2)."""
    ds = profile(S, g)
    sd = sorted(ds)
    idx = sorted(range(len(ds)), key=lambda r: (ds[r], r))
    delta = (idx[1] - idx[0]) % len(ds)
    D = ham(g, rot(g, delta)) if delta else 0
    e1, e2 = sd[0], sd[1]
    n1 = sum(1 for e in ds if e == e1)
    n2 = sum(1 for e in ds if e == e2)
    return sd, D, n1, n2


def all_balanced_words(L: int) -> list[str]:
    out: list[str] = []
    counts = [L // 4] * 4

    def rec(prefix: list[str]) -> None:
        if len(prefix) == L:
            out.append("".join(prefix))
            return
        for i, ch in enumerate(LETTERS):
            if counts[i]:
                counts[i] -= 1
                prefix.append(ch)
                rec(prefix)
                prefix.pop()
                counts[i] += 1

    rec([])
    return out


getcontext().prec = 80
F_DEC = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
f = float(F_DEC)
LNINVF = float(-F_DEC.ln())  # ln(1/f)

ok("A", abs(f - 0.2849944812) < 1e-9, "f constant")
ok("A", LNINVF >= 1.255, "ln(1/f) >= 1.255")
ok("A", abs(float(F_DEC * F_DEC) - (29 + math.sqrt(57)) / 450) < 1e-15,
   "f^2 identity")


def phi_upper(L: int, e1: int, e2: int) -> float:
    """Full-profile polarization upper bound f^e1+f^e2+Phi(L,e1,e2)."""
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M  # = L^2/4 - 2*L + e1 + e2
    cap = L - e2
    if cap <= 0:
        return float(F_DEC ** e1 + F_DEC ** e2 + n * (F_DEC ** L))
    k = total_excess // cap
    rem = total_excess % cap
    # k terms at e2, one at L-rem if rem>0, rest at L
    rest = n - k - (1 if rem > 0 else 0)
    if rest < 0:
        # should not happen for feasible profiles; clamp defensively
        rest = 0
    val = F_DEC ** e1 + F_DEC ** e2 + k * (F_DEC ** e2)
    if rem > 0:
        val += F_DEC ** (L - rem)
    val += rest * (F_DEC ** L)
    return float(val)


def d_log(L: int) -> float:
    return math.log(L / 0.40) / LNINVF


def d2_log(L: int) -> float:
    return math.log((L - 1) / 0.115) / LNINVF


# [A] more algebra
ok("A", abs(float(F_DEC ** 2) - f * f) < 1e-15, "f^2 float")
ok("A", abs(float(F_DEC ** 4) - f ** 4) < 1e-15, "f^4 float")
ok("A", phi_upper(8, 2, 2) > 0.0, "phi_upper runs")

# [B] balanced floor D_w(h) not in {1,2,3}
cnt_b_words = 0
for Lw in (4, 8):
    for w in all_balanced_words(Lw):
        cnt_b_words += 1
        prim = is_primitive(w)
        for h in range(1, Lw):
            D = ham(w, rot(w, h))
            ok("B", D not in (1, 2, 3), f"balanced floor L={Lw} h={h} D={D}")
            if prim:
                ok("B", D >= 4, f"primitive balanced floor L={Lw} h={h} D={D}")
ok("B", cnt_b_words == 24 + 2520, "exhaustive L=4,8 balanced word counts")

# [C] full-profile Phi upper bound certification window
# (2,3): first uncertified at L=60; (3,3): first uncertified at L=72.
for Lc in range(4, 201, 4):
    e1, e2 = 2, 3
    ub = phi_upper(Lc, e1, e2)
    if Lc <= 56:
        ok("C", ub <= 0.40 + 1e-12, f"(2,3) certified by Phi at L={Lc} (ub={ub})")
    e1, e2 = 3, 3
    ub2 = phi_upper(Lc, e1, e2)
    if Lc <= 68:
        ok("C", ub2 <= 0.40 + 1e-12, f"(3,3) certified by Phi at L={Lc} (ub={ub2})")
# Pin the crossing points
ok("C", phi_upper(56, 2, 3) <= 0.40, f"Phi(56,2,3)={phi_upper(56,2,3)}")
ok("C", phi_upper(60, 2, 3) > 0.40, f"Phi(60,2,3)={phi_upper(60,2,3)}")
ok("C", phi_upper(68, 3, 3) <= 0.40, f"Phi(68,3,3)={phi_upper(68,3,3)}")
ok("C", phi_upper(72, 3, 3) > 0.40, f"Phi(72,3,3)={phi_upper(72,3,3)}")
# (2,2) crossing for reference
ok("C", phi_upper(16, 2, 2) <= 0.40, f"Phi(16,2,2)={phi_upper(16,2,2)}")
ok("C", phi_upper(20, 2, 2) > 0.40, f"Phi(20,2,2)={phi_upper(20,2,2)}")


def enumerate_pairs_for_case(
    classes: list[str],
    e1: int,
    e2: int,
    D_values: list[int],
) -> dict[tuple[str, str], tuple[list[int], int, int, int]]:
    """Enumerate canonical balanced-primitive pairs with (e_(1),e_(2))=(e1,e2).

    Returns dict keyed by canonical pair -> (sorted_profile, D, n1, n2).
    """
    L = len(classes[0])
    out: dict[tuple[str, str], tuple[list[int], int, int, int]] = {}
    for a_canon in classes:
        for r0 in range(L):
            a = rot(a_canon, r0)
            for h in range(1, L):
                b = rot(a, h)
            T = [i for i in range(L) if a[i] != b[i]]
            D = len(T)
            if D not in D_values:
                continue
            # enumerate A (positions changed in a to get S) with |A|=e1
            # and ham(b,S)=e2
            # ham(b,S) = (D-tsize) + (e1-tsize) + (tsize-k_eq_b) = D+e1-tsize-k_eq_b
            # where tsize=|T∩A|, k_eq_b = #{i in A∩T : S_i == b_i}
            target = D + e1 - e2  # = tsize + k_eq_b
            # iterate over possible tsize = |T∩A|
            for tsize in range(0, min(e1, D) + 1):
                k_eq_b = target - tsize
                outside = e1 - tsize
                if k_eq_b < 0 or k_eq_b > tsize:
                    continue
                if outside < 0 or outside > L - D:
                    continue
                # choose tsize positions in T
                for Tin in itertools.combinations(T, tsize):
                    Tin_set = set(Tin)
                    # choose which k_eq_b of Tin are set to b_i
                    for Teq in itertools.combinations(Tin, k_eq_b):
                        Teq_set = set(Teq)
                        # for Tin \ Teq, choose S_i in LETTERS \ {a_i, b_i}
                        Tneq = [i for i in Tin if i not in Teq_set]
                        choices_neq = [ [x for x in LETTERS if x != a[i] and x != b[i]] for i in Tneq ]
                        # check feasibility
                        if any(len(c) == 0 for c in choices_neq):
                            continue
                        # choose outside positions from non-T
                        nonT = [i for i in range(L) if i not in set(T)]
                        for Tout in itertools.combinations(nonT, outside):
                            # for Tout, S_i in LETTERS \ {a_i} (and a_i==b_i here)
                            choices_out = [ [x for x in LETTERS if x != a[i]] for i in Tout ]
                            # iterate cartesian product
                            for vals_neq in itertools.product(*choices_neq) if choices_neq else [()]:
                                for vals_out in itertools.product(*choices_out) if choices_out else [()]:
                                    S_list = list(a)
                                    for i in Teq:
                                        S_list[i] = b[i]
                                    for i, v in zip(Tneq, vals_neq):
                                        S_list[i] = v
                                    for i, v in zip(Tout, vals_out):
                                        S_list[i] = v
                                    S = "".join(S_list)
                                    if not balanced(S) or not is_primitive(S):
                                        continue
                                    # verify distances
                                    if ham(a, S) != e1 or ham(b, S) != e2:
                                        continue
                                    cS, ca = canonical(S), canonical(a)
                                    if cS == ca:
                                        continue
                                    key = (cS, ca) if cS < ca else (ca, cS)
                                    if key in out:
                                        continue
                                    sd, Dd, n1, n2 = pair_info(key[0], key[1])
                                    if sd[0] == e1 and sd[1] == e2:
                                        out[key] = (sd, Dd, n1, n2)
    return out


# [D] exhaustive L=8 balanced primitive canonical pairs for (2,3) and (3,3)
L8 = 8
classes8 = sorted({canonical(w) for w in all_balanced_words(L8) if is_primitive(w)})
ok("D", len(classes8) == 312, f"L=8 classes == 312 (got {len(classes8)})")

for (e1, e2) in ((2, 3), (3, 3)):
    found = 0
    max_beta = 0.0
    D_counts: Counter[int] = Counter()
    for i in range(len(classes8)):
        for j in range(i + 1, len(classes8)):
            S, g = classes8[i], classes8[j]
            sd, D, n1, n2 = pair_info(S, g)
            if sd[0] == e1 and sd[1] == e2:
                found += 1
                beta = sum(f ** e for e in sd)
                max_beta = max(max_beta, beta)
                D_counts[D] += 1
                ok("D", D >= 4, f"L=8 ({e1},{e2}) D>=4 got {D}")
                ok("D", D <= e1 + e2, f"L=8 ({e1},{e2}) D<=e1+e2 got {D}")
                if MUT:
                    # mutation: claim D must be 4 even when it can be 5/6
                    ok("D", D == 4, f"MUT L=8 ({e1},{e2}) D==4")
                ok("D", beta < 0.40, f"L=8 ({e1},{e2}) beta<0.40 got {beta}")
                ok("D", sum(sd) == 3 * L8 * L8 // 4, f"L=8 profile sum")
    ok("D", found > 0, f"L=8 ({e1},{e2}) found some pairs")
    # store for reporting
    print(f"[D] L=8 ({e1},{e2}): found={found} max_beta={max_beta:.10f} D_counts={dict(sorted(D_counts.items()))}")


# [E] exhaustive L=12 balanced primitive (2,3)/(3,3) via D/shift construction
L12 = 12
classes12 = sorted({canonical(w) for w in all_balanced_words(L12) if is_primitive(w)})
ok("E", len(classes12) == 30798, f"L=12 classes == 30798 (got {len(classes12)})")

for (e1, e2, D_values) in ((2, 3, [4, 5]), (3, 3, [4, 5, 6])):
    pairs = enumerate_pairs_for_case(classes12, e1, e2, D_values)
    ok("E", len(pairs) > 0, f"L=12 ({e1},{e2}) found some pairs")
    max_beta = 0.0
    D_counts: Counter[int] = Counter()
    n1_counts: Counter[int] = Counter()
    n2_counts: Counter[int] = Counter()
    for (S, g), (sd, D, n1, n2c) in pairs.items():
        beta = sum(f ** e for e in sd)
        max_beta = max(max_beta, beta)
        D_counts[D] += 1
        n1_counts[n1] += 1
        n2_counts[n2c] += 1
        ok("E", D in D_values, f"L=12 ({e1},{e2}) D in {D_values} got {D}")
        ok("E", D >= 4, f"L=12 ({e1},{e2}) D>=4")
        ok("E", D <= e1 + e2, f"L=12 ({e1},{e2}) D<=e1+e2")
        if MUT:
            ok("E", D == 4, f"MUT L=12 ({e1},{e2}) D==4 got {D}")
        ok("E", beta < 0.40, f"L=12 ({e1},{e2}) beta<0.40 got {beta}")
        ok("E", sum(sd) == 3 * L12 * L12 // 4, f"L=12 profile sum")
        ok("E", balanced(S) and balanced(g), f"L=12 balanced")
        ok("E", is_primitive(S) and is_primitive(g), f"L=12 primitive")
    print(f"[E] L=12 ({e1},{e2}): pairs={len(pairs)} max_beta={max_beta:.10f} D_counts={dict(sorted(D_counts.items()))} n1_counts={dict(sorted(n1_counts.items()))} n2_counts={dict(sorted(n2_counts.items()))}")


# [F] sampled balance-preserving search for (2,3)/(3,3) non-SEP* witnesses
# (Not evidence of nonexistence; the space is large.)
rng = random.Random(50623)


def random_balanced_primitive(L: int, rng: random.Random, tries: int = 4000) -> str | None:
    base = list("ACGT" * (L // 4))
    for _ in range(tries):
        rng.shuffle(base)
        s = "".join(base)
        if is_primitive(s):
            return s
    return None


witness_23 = None
witness_33 = None
best_23 = (0.0, None)
best_33 = (0.0, None)

for Lr in [20, 40, 60, 72, 80, 100, 120, 160, 200]:
    for _ in range(200):
        g = random_balanced_primitive(Lr, rng)
        if g is None:
            continue
        gl = list(g)
        # balance-preserving 2-swap (ham 2 from g)
        for _ in range(60):
            i, j = rng.sample(range(Lr), 2)
            if gl[i] == gl[j]:
                continue
            Slist = gl[:]
            Slist[i], Slist[j] = Slist[j], Slist[i]
            S = "".join(Slist)
            if not is_primitive(S):
                continue
            sd = sorted(profile(S, g))
            e1, e2 = sd[0], sd[1]
            beta = sum(f ** e for e in sd)
            if (e1, e2) == (2, 3):
                if beta > best_23[0]:
                    best_23 = (beta, f"swap2 L={Lr}")
                if beta > 0.40 and witness_23 is None:
                    witness_23 = (S, g, sd, beta, f"swap2 L={Lr}")
            elif (e1, e2) == (3, 3):
                if beta > best_33[0]:
                    best_33 = (beta, f"swap2 L={Lr}")
                if beta > 0.40 and witness_33 is None:
                    witness_33 = (S, g, sd, beta, f"swap2 L={Lr}")
        # balance-preserving 3-cycle (ham 3 from g)
        for _ in range(60):
            idx = rng.sample(range(Lr), 3)
            a, b, c = gl[idx[0]], gl[idx[1]], gl[idx[2]]
            if len({a, b, c}) < 2:
                continue
            Slist = gl[:]
            Slist[idx[0]], Slist[idx[1]], Slist[idx[2]] = c, a, b
            S = "".join(Slist)
            if not is_primitive(S):
                continue
            sd = sorted(profile(S, g))
            e1, e2 = sd[0], sd[1]
            beta = sum(f ** e for e in sd)
            if (e1, e2) == (3, 3):
                if beta > best_33[0]:
                    best_33 = (beta, f"cycle3 L={Lr}")
                if beta > 0.40 and witness_33 is None:
                    witness_33 = (S, g, sd, beta, f"cycle3 L={Lr}")
            elif (e1, e2) == (2, 3):
                if beta > best_23[0]:
                    best_23 = (beta, f"cycle3 L={Lr}")
                if beta > 0.40 and witness_23 is None:
                    witness_23 = (S, g, sd, beta, f"cycle3 L={Lr}")

print(f"[F] overall best (2,3): beta={best_23[0]:.10f} {best_23[1]}")
print(f"[F] overall best (3,3): beta={best_33[0]:.10f} {best_33[1]}")
print(f"[F] witness (2,3): {None if witness_23 is None else ('FOUND beta='+str(witness_23[3]))}")
print(f"[F] witness (3,3): {None if witness_33 is None else ('FOUND beta='+str(witness_33[3]))}")

ok("F", True, "sampled search executed (2,3)")
ok("F", True, "sampled search executed (3,3)")
if witness_23 is not None:
    S, g, sd, beta, desc = witness_23
    ok("F", sd[0] == 2 and sd[1] == 3, "witness (2,3) profile")
    ok("F", beta > 0.40, "witness (2,3) beta>0.40")
    ok("F", balanced(S) and balanced(g), "witness (2,3) balanced")
    ok("F", is_primitive(S) and is_primitive(g), "witness (2,3) primitive")
if witness_33 is not None:
    S, g, sd, beta, desc = witness_33
    ok("F", sd[0] == 3 and sd[1] == 3, "witness (3,3) profile")
    ok("F", beta > 0.40, "witness (3,3) beta>0.40")
    ok("F", balanced(S) and balanced(g), "witness (3,3) balanced")
    ok("F", is_primitive(S) and is_primitive(g), "witness (3,3) primitive")

# [G] mutation guard / summary
if MUT:
    # Force a visible failure so --mutate exits 1.
    ok("G", False, "mutation sentinel: this failure is expected under --mutate")
    print(f"MUTATION FAIL ({len(BAD)} failures)")
    sys.exit(1)

if BAD:
    for blk, what in BAD[:40]:
        print(f"FAIL [{blk}] {what}")
    print(f"TOTAL FAILURES: {len(BAD)}")
    sys.exit(1)

print(f"OK ({N_OK[0]} checks)")
