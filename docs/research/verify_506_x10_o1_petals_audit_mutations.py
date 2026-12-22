#!/usr/bin/env python3
"""Mutation tests of the packet verifier verify_506_x10_o1_petals.py.

Companion of the independent audit x10-o1-petals-506-review.md (#506, M2, O1).
Each mutation applies the same assertion that accepts the true datum to a
mutated datum (data-level) or to a variant of the statement (statement-level);
every one must raise AssertionError.  The 6 mutations of the packet verifier's
own block [G] are not repeated here; these are 16 further ones.

Run from docs/research/: python3 verify_506_x10_o1_petals_audit_mutations.py
"""

import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("V", HERE / "verify_506_x10_o1_petals.py")
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)
V.COUNT[0] = 0

results = []


def caught(name, fn):
    try:
        fn()
    except AssertionError as exc:
        results.append((name, "caught", str(exc)[:60]))
        return
    results.append((name, "NOT CAUGHT", ""))


# ---------------- data-level: the same assertion on a mutated datum
caught("B5 maxgroup+1",
       lambda: V.check_boundary(V.boundary(5), dict(V.BOUNDARY[5], maxgroup=6)))
caught("B6 pairs+1",
       lambda: V.check_boundary(V.boundary(6), dict(V.BOUNDARY[6], pairs=10051)))
caught("B7 shared=1",
       lambda: V.check_boundary(V.boundary(7), dict(V.BOUNDARY[7], shared=1)))
caught("D8-14 groups+1",
       lambda: V.check_census(V.census(8, 14), dict(V.CENSUS[(8, 14)], groups=5)))
caught("D8-16 shared1=1",
       lambda: V.check_census(V.census(8, 16), dict(V.CENSUS[(8, 16)], shared1=1)))
caught("D9-14 words+1",
       lambda: V.check_census(V.census(9, 14), dict(V.CENSUS[(9, 14)], words=2539)))
caught("K7 len25+1",
       lambda: V.check(sum(V.LEN_K7[1:25] + [V.LEN_K7[25] + 1]) == V.CAP24["cycles"],
                       "cap-24 total"))
caught("K7 len16+1",
       lambda: V.check(V.LEN_K7[:16] + [V.LEN_K7[16] + 1] == V.LEN_K7[:17],
                       "per-length prefix"))
caught("CAP24 pairs=288",
       lambda: V.check(dict(V.CAP24, pairs=288) ==
                       dict(cycles=938076, groups=257, maxgroup=4, pairs=287,
                            mixed=0, shared=0), "cap-24 pin"))
caught("CAP24 mixed=1",
       lambda: V.check(dict(V.CAP24, mixed=1)["mixed"] == 0 and V.CAP24["shared"] == 0,
                       "cap-24 mixed"))
caught("mask popcount 4",
       lambda: V.check([(1 << 0) | (1 << 63), (1 << 0) | (1 << 63), 0, 0][0].bit_count() == 4,
                       "wide mask popcount"))
caught("mask words truncated",
       lambda: V.check([(1 << 0) | (1 << 63), 0, 0, 0] ==
                       [(1 << 0) | (1 << 63), (1 << 0) | (1 << 63), 0, 0],
                       "wide mask words"))

# ---------------- statement-level
L = 5
cycles = V.db_cycles(4, 1 << 4)
words = [w for n in cycles for w in cycles[n]]
groups = {}
for w in words:
    groups.setdefault(V.signature(w, L), []).append(w)
pair = None
for g in groups.values():
    for i in range(len(g)):
        for j in range(i + 1, len(g)):
            if len(V.vertex_set(g[i], L) & V.vertex_set(g[j], L)) >= 2:
                pair = (g[i], g[j])
if pair is None:
    raise SystemExit("no k>=2 pair")
# k=1 is essential in Theorem 3.2: a k>=2 equal pair exists, so "no equal pair
# at all" is false and the k=1 hypothesis carries the theorem
k2 = any(len(V.vertex_set(g[i], L) & V.vertex_set(g[j], L)) >= 2
         for g in groups.values() for i in range(len(g)) for j in range(i + 1, len(g)))
caught("k>=2 equal pair exists", lambda: V.check(not k2, "no equal pair at all"))
# Theorem 3.1's L-1 bound cannot be extended to min = L: the pair has min
# length 15 >= L
caught("Thm 3.1 extended to min=L",
       lambda: V.check(min(len(pair[0]), len(pair[1])) <= L - 1, "min<=L-1"))
# the period step needs p = q: an imprimitive power shares windows at another length
C = (0, 0, 1, 1)
Y = C * 3
shared = ({tuple(C[(x + t) % 4] for t in range(4)) for x in range(4)} &
          {tuple(Y[(x + t) % 12] for t in range(4)) for x in range(12)})
caught("period step without p=q",
       lambda: V.check(len(shared) == 0 or len(Y) == len(C),
                       "a shared window forces equal length"))
# the equal groups at L=5 are equal-length (length rigidity in this range)
caught("length rigidity at L=5",
       lambda: V.check(any(len(g[i]) != len(g[j]) for g in groups.values()
                           for i in range(len(g)) for j in range(i + 1, len(g))),
                       "no unequal pair"))

for name, status, msg in results:
    print(f"{status:10s} {name:32s} {msg}")
print("total", len(results), "caught", sum(1 for r in results if r[1] == "caught"))
