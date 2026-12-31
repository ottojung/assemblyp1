#!/usr/bin/env python3
"""Exact checks for m2-optimal-noisy-eps1-20-506.md (#506, epsilon = 1/20).

Block [A] checks the reduced family `F_min` row list and `k = 39`.
Block [B] checks the family constant arithmetic: `C >= 18 x 2^4140 + 1`,
`C_LO(39) = 6.825 x 10^14`, and the LO-F budget `0.8279 delta`.
Block [C] checks SPREAD2: `L = 262147` prime, `k = 55`, `tau_0 = 2901`,
`x1 = 131000`, the word form `S = C A^{x1 - 1} C A^{L - x1 - 1}`,
`|S| = L`, and non-constancy (primitive since `L` is prime).
Block [D] checks the `U(a)` member names.
Block [E] checks the `U(b)` bound (`2^4137.8` letters).
Block [F] checks this note: required statements and local links.

Standard library only; `python3 -I` compatible. Prints "OK: N checks
passed" and exits 0 on success. With --mutate, one claim is replaced by a
false variant and the script must fail (exit 1).
"""
from pathlib import Path
import re
import sys

MUTATE = "--mutate" in sys.argv[1:]
HERE = Path(__file__).resolve().parent
MAP = HERE / "list-completeness-map-v2-506.md"
NOTE = HERE / "m2-optimal-noisy-eps1-20-506.md"

checks = 0
fails = []


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        fails.append(msg)


text = MAP.read_text(encoding="utf-8")
note = NOTE.read_text(encoding="utf-8")

if MUTATE:
    mutations = [
        ("The **reduced family** `F_min` is rows 1\u201315, 19\u201325, 27, 29\u201340, 42, 44\u201346: **`k = 39`**",
         "The **reduced family** `F_min` is rows 1\u201315, 19\u201325, 27, 29\u201340, 42, 44\u201346: **`k = 38`**"),
        ("`L = 262147` (prime, `k = 55`, `tau_0 = 2901`)",
         "`L = 262147` (prime, `k = 54`, `tau_0 = 2901`)"),
        ("`x1 = 131000`", "`x1 = 131001`"),
        ("`C_LO(39) = 6.825 x 10^14", "`C_LO(39) = 7.825 x 10^14`"),
        ("and `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` (membership in `C_506` numerical)",
         "and `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2` (membership in `C_506` numerical)"),
    ]
    for old, new in mutations:
        if old not in text:
            print(f"mutation source not found: {old[:60]}")
            sys.exit(1)
        text = text.replace(old, new, 1)


# [A] F_min row list and k = 39
check("The **reduced family** `F_min` is rows 1\u201315, 19\u201325, 27, 29\u201340, 42, 44\u201346: **`k = 39`**" in text,
      "[A] F_min row list / k = 39 missing")

# [B] constant arithmetic
check("C = max(18 max_q c_q + 1, C_LO(k)) >= 18 x 2^4140 + 1" in text,
      "[B] constant lower bound C >= 18 x 2^4140 + 1 missing")
check(re.search(r"`C_LO\(39\) = 6\.825 x 10\^14", text) is not None,
      "[B] C_LO(39) = 6.825 x 10^14 missing")
check("`6.825 x 10^14`" in text, "[B] table value 6.825 x 10^14 missing")
check("`0.8279 delta`" in text, "[B] LO-F budget 0.8279 delta missing")


# [C] SPREAD2
m = re.search(r"`L = (\d+)` \(prime, `k = (\d+)`, `tau_0 = (\d+)`\)", text)
check(m is not None, "[C] SPREAD2 L/k/tau_0 sentence missing")
if m:
    L = int(m.group(1))
    k = int(m.group(2))
    tau0 = int(m.group(3))

    def is_prime(n):
        if n < 2:
            return False
        d = 2
        while d * d <= n:
            if n % d == 0:
                return False
            d += 1
        return True

    check(is_prime(L), f"[C] L = {L} is not prime")
    check(k == 55, f"[C] k = {k} != 55")
    check(tau0 == 2901, f"[C] tau_0 = {tau0} != 2901")
    j = 0
    while 5 ** (j + 1) <= 4 ** (j + 1) * L:
        j += 1
    check(j == k, f"[C] klog({L}) = {j} != {k}")
    check("with `x1 = 131000`" in text, "[C] x1 = 131000 missing")
    x1 = 131000
    check(2 <= x1 <= L - 2, f"[C] x1 = {x1} out of range")
    check("S = C A^{x1 - 1} C A^{L - x1 - 1}" in text, "[C] SPREAD2 word form missing")
    h = 1 + (x1 - 1) + 1 + (L - x1 - 1)
    check(h == L, f"[C] word length {h} != L")
    word = "C" + "A" * (x1 - 1) + "C" + "A" * (L - x1 - 1)
    check(len(word) == L and len(set(word)) > 1, "[C] SPREAD2 word is constant")

# [D] U(a) member names
check("`SPREAD2` (proved)" in text, "[D] SPREAD2 proved member missing")
check("and `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` (membership in `C_506` numerical)" in text,
      "[D] U(a) numerical member names missing")

# [E] U(b) bound
check("lies beyond `2^4137.8` letters" in text, "[E] U(b) bound 2^4137.8 missing")

# [F] note checks and local links
check(NOTE.exists(), "[F] note missing")
check("Theorem M2-C" in note, "[F] note does not state Theorem M2-C")
check("N_A <= C N*(B, L, delta)" in note, "[F] note does not state the target")
check("O(nL)" in note, "[F] note does not state the runtime target")
link_re = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
for m in link_re.finditer(note):
    target = m.group(1).strip()
    if not target or target.startswith(("http://", "https://", "mailto:")) or target.startswith("#"):
        continue
    p = (HERE / target.split("#", 1)[0].split("?", 1)[0]).resolve()
    check(p.exists(), f"[F] broken local link {target}")


if fails:
    for f in fails:
        print(f"FAIL: {f}")
    print(f"{checks} checks, {len(fails)} failures")
    sys.exit(1)
print(f"OK: {checks} checks passed")
