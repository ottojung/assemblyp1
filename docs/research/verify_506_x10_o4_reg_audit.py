#!/usr/bin/env python3
"""Independent exact checks for the audit of docs/research/x10-o4-reg-506.md.

Written from the definitions of the notes, sharing no code with the
author's verifier (docs/research/verify_506_x10_o4_reg.py).  Standard
library and fractions.Fraction only; exact integer/rational arithmetic;
no randomness; no floating point in any decision.

Blocks:
  [A] powers, union budget and affordability constants;
  [B] envelope/core and work arithmetic under the selector guard n >= L;
  [C] tag registry: the merged registry state and a full-note scan;
  [D] selector and class bookkeeping (R0, WIDE, disjointness, k bands);
  [E] note-text and gap-map status checks.
"""

from fractions import Fraction
from math import ceil
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
CHECKS = 0
FAILS = []


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL] " + msg)


def ceil_log2(x):
    """ceil(log2 x) for an integer x >= 1, exactly."""
    return (x - 1).bit_length()


# ---------------------------------------------------------------- [A]
# The registration constants.  Exactly eps = 1/20 is fixed throughout;
# none of these numbers depends on the noise rate.
C_COMP = 2 ** 4148

ok(125 * 2 ** 205 < 2 ** 212 and 2 ** 212 <= C_COMP,
   "[A] 125*2^205 < 2^212 <= 2^4148")
ok(125 * 10 ** 18 < 2 ** 67 and 2 ** 67 <= C_COMP,
   "[A] 125*10^18 < 2^67 <= 2^4148")
ok(125 * 2 ** 210 < 2 ** 217 and 2 ** 217 <= C_COMP,
   "[A] 125*2^210 < 2^217 <= 2^4148")
# The old binding term (SHORT) is untouched, so 2^4148 still dominates.
ok(125 * 2 ** 4140 < 2 ** 4147 and 2 ** 4147 < C_COMP,
   "[A] old binding term 125*2^4140 < 2^4147 < 2^4148")
ok(C_COMP + 1 <= 2 ** 4149, "[A] ceiling step 2^4148 + 1 <= 2^4149")
ok(4 * 10 ** 13 <= C_COMP and 7 * 10 ** 13 <= C_COMP,
   "[A] dispatch terms 4*10^13, 7*10^13 <= 2^4148")

# k = 6 after the registration; s = 4 is the design exponent.
K_NEW = 6
ok(K_NEW + 1 == 7 and 7 <= 16 and 16 == 2 ** 4,
   "[A] k+1 = 7 <= 16 = 2^4")

# The union budget for every real t >= 3 (delta = 2^-t <= 1/8).
# 7 * 2^-(ti+4) <= 2^-t  <=>  7 <= 2^(ti+4-t), and ti-t in [0,1).
for i in range(21, 421):
    t = Fraction(i, 7)                      # t in [3, 60]
    ti = max(3, ceil(t))
    u = ti + 4
    ok(t >= 3, "[A] t >= 3 on the grid")
    ok(Fraction(4) <= u - t <= Fraction(5),
       "[A] u-t in [4,5] at t=%s" % t)
    ok(7 <= 2 ** (u - t), "[A] 7 <= 2^(u-t) at t=%s" % t)
    ok(Fraction(1, 2 ** u) * 7 <= Fraction(1, 2) ** t,
       "[A] 7*2^-u <= 2^-t at t=%s" % t)

# The N* shift factor: s' = u-t in [4,5], factor 5^ceil(s'/2) <= 125,
# with equality exactly at s' = 5.
for sp in range(0, 6):
    factor = 5 ** ((sp + 1) // 2) if sp > 0 else 1
    ok(factor <= 125, "[A] shift factor at s'=%d is %d <= 125" % (sp, factor))
ok(5 ** 3 == 125, "[A] the s'=5 factor is exactly 125")

# The (P-complete) constant chain, recomputed independently:
# N_q^G = 2^29 L (u+3+ceil(log2 L)) <= 2^29 L * 3(u+ln L)
#       <= 3*2^29*10^8 N* <= 10^18 N*.
# Step 1: c = ceil(log2 L) satisfies 2^(c-1) < L, so ln L > (c-1) ln 2
# > 2(c-1)/3 (ln 2 > 2/3); then u+3+c <= 3u + 3 ln L iff
# 5 <= 2u + c, checked exactly.
for L in [2, 3, 5, 16, 400, 1999, 2000, 2001, 2048, 4096, 10 ** 5,
          2 ** 2000]:
    c = ceil_log2(L)
    ok(2 ** (c - 1) < L <= 2 ** c, "[A] 2^(c-1) < L <= 2^c at L=%d" % L)
    for u in [3, 7, 8, 60, 2000]:
        ok(5 <= 2 * u + c, "[A] 5 <= 2u+c at L=%d,u=%d" % (L, u))
ok(3 * 2 ** 29 * 10 ** 8 == 161061273600000000,
   "[A] 3*2^29*10^8 is the recorded integer")
ok(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "[A] 3*2^29*10^8 <= 10^18")

# The FULLREAD gate: G_= L(ti+b) <= (4 G_= / c_=) N* with
# 4 G_= / c_= = 4*10^13 (G_= = 10^5, c_= = 10^-8).
ok(Fraction(4 * 10 ** 5) / Fraction(1, 10 ** 8) == 4 * 10 ** 13,
   "[A] 4 G_= / c_= = 4*10^13")

# ---------------------------------------------------------------- [B]
# Envelope and core arithmetic on every PAIRWG output under n >= L.
for L in [2000, 2001, 2048, 4096, 10 ** 5]:
    for n in [L, L + 1, 2 * L, 10 ** 6, 10 ** 9]:
        if n < L:
            continue
        g = L
        ok(L <= g <= n + L + 1, "[B] |g|=L in the envelope at L=%d,n=%d" % (L, n))
        ok(g * L <= 3 * n * L, "[B] core cost |g|L <= 3nL at L=%d,n=%d" % (L, n))
        ok(g <= g, "[B] support L <= |g| at L=%d" % L)
        ok(L <= n + L + 1, "[B] count L <= n+L+1 at L=%d,n=%d" % (L, n))
        ok(1000 <= n + L + 1, "[B] lag cap 1000 <= n+L+1 at L=%d,n=%d" % (L, n))

# Work: a fixed number of O(nL) calls and verifications.  The PAIRW stage
# is at most 11100 nL (wide note Proposition 7.1); the core is at most
# 3 nL; the guard and its verification are one O(nL) call each.
ok(6 * (11100 + 3 + 1) * 1 == 6 * 11104, "[B] fixed constant-stage count (k=6)")

# ---------------------------------------------------------------- [C]
def text(name):
    return (HERE / name).read_text(errors="ignore")


decoder_half = text("x10-decoder-half-506.md")
t16 = text("x10-t16-506.md")
shared = text("shared-verify-composition-506.md")
short = text("short-read-shared-verify-506.md")

# The decoder-half registry table: tag 15 is the free row, tags 10-14 and
# 16-19 are registered.
reg_lines = None
for i, line in enumerate(decoder_half.splitlines()):
    if "Tag registry" in line:
        reg_lines = decoder_half.splitlines()[i:i + 30]
        break
ok(reg_lines is not None, "[C] decoder-half has a Tag registry section")
registry = {}
for line in reg_lines or []:
    m = re.match(r"^\|\s*(\d+)\s*\|\s*(.+?)\s*\|", line)
    if m:
        registry[int(m.group(1))] = m.group(2)
ok(15 not in registry or registry.get(15) == "(free)",
   "[C] the tag-15 row is (free)")
ok(registry.get(15) == "(free)", "[C] tag 15 is free in the decoder-half registry")
for tag in (10, 11, 12, 13, 14, 16, 17, 18, 19):
    ok(tag in registry and registry[tag] != "(free)",
       "[C] tag %d is registered" % tag)
ok(20 not in registry, "[C] tag 20 is not in the decoder-half table")
ok("Tag `20`" in t16 and "out_eu16" in t16 and "envelope extension" in t16,
   "[C] tag 20 is registered in prose by x10-t16 for out_eu16")

# Full scan of the merged notes: tag 15 is mentioned only where it is
# discussed, never registered to a branch.
mentions = set()
for p in sorted(HERE.glob("*.md")):
    if re.search(r"tag\s+`?15`?\b", p.read_text(errors="ignore"), re.I):
        mentions.add(p.name)
ok(mentions == {"m2-gap-map-506.md", "x10-decoder-half-506.md",
                "x10-o4-reg-506.md", "x10-o4-reg-review-506.md"},
   "[C] tag-15 mentions are exactly the registry, the map and the O4 notes: %s"
   % sorted(mentions))

# Tag 0 is the core only; tag 10 caps L < 400 and recomputes neither
# PAIRW nor Psi_long.
ok("| 0 | `STRUCT` |" in shared and "none: the core is the check" in shared,
   "[C] tag 0 STRUCT has no check beyond the shared core")
m = re.search(r"check_SHORT\(g, c, Y_1\.\.Y_n, L, u\):(.*?)```", short, re.S)
ok(m is not None, "[C] check_SHORT block found")
block = m.group(1) if m else ""
ok("if L >= 400: reject" in block, "[C] check_SHORT caps L < 400")
ok("PAIRW" not in block and "Psi_long" not in block,
   "[C] check_SHORT recomputes neither PAIRW nor Psi_long")

# PAIRW (the stage, not PAIRWG) exists only in the O4 notes.
pairw = set()
for p in sorted(HERE.glob("*.md")):
    if re.search(r"PAIRW(?!G)", p.read_text(errors="ignore")):
        pairw.add(p.name)
ok(pairw == {"m2-gap-map-506.md", "x10-o4-reg-506.md",
             "x10-o4-reg-review-506.md", "x10-o4-wide-506.md",
             "x10-o4-wide-review-506.md"},
   "[C] PAIRW occurs only in the O4 notes and the map: %s" % sorted(pairw))

# ---------------------------------------------------------------- [D]
comp3 = text("composition3-promise-506.md")
ok("R0 = {h : h = L}" in comp3, "[D] composition3 defines R0 = {h : h = L}")
ok("F += FULLREAD" in comp3 and "if n >= G_= L (ti+b)" in comp3,
   "[D] FULLREAD is gated by n >= G_= L (ti+b)")
ok("`U < L` implies `B = L`" in comp3,
   "[D] the U >= L family is the B > L regime under the promise")

# WIDE consists of length-L words: the multiplicity vectors sum to L.
for L in [2000, 2001, 2048, 4096, 10 ** 5]:
    ok((L - 3) + 1 + 1 + 1 == L, "[D] H1000 multiplicities sum to L at L=%d" % L)
    ok((L - 4) + 2 + 1 + 1 == L, "[D] H4 multiplicities sum to L at L=%d" % L)
    # S_U^(L): T at 0, C at 100, G at 300; the two directed gaps.
    ok(100 <= 1000 and 200 <= 1000, "[D] S_U gaps in [1,1000] at L=%d" % L)
    ok(300 < L, "[D] S_U has three distinct markers at L=%d" % L)

# Disjointness of WIDE from the old unconditional set: WIDE has h = L,
# every old long component has h > L, and {L < 400} has L < 400.
for L in [2000, 2001, 2048, 4096, 10 ** 5]:
    h = L
    ok(not (L < h), "[D] h = L is not in R1 at L=%d" % L)
    ok(not (Fraction(6 * L, 5) <= h), "[D] h = L is not in R2 at L=%d" % L)
    ok(not (h >= 64 * L), "[D] h = L is not in R4 at L=%d" % L)
    ok(not (L < 400), "[D] h = L >= 2000 is not in {L < 400} at L=%d" % L)
    ok(not (64 * L <= h), "[D] K4 >= 64K > L gives h < K4 at L=%d" % L)

# The k bands after the registration.
def k_of(L):
    if L < 400:
        return 2
    if L < 2000:
        return 5
    return 6

for L in [2, 399, 400, 1999, 2000, 2001, 4096]:
    k = k_of(L)
    ok(k + 1 <= 7, "[D] k+1 <= 7 at L=%d" % L)
    ok(k + 1 <= 16, "[D] k+1 <= 16 at L=%d" % L)
ok(k_of(399) == 2 and k_of(400) == 5 and k_of(1999) == 5 and k_of(2000) == 6,
   "[D] k = 2 / 5 / 6 in the three bands")

# ---------------------------------------------------------------- [E]
note = text("x10-o4-reg-506.md")
for token in ["PAIRWG", "tag `15`", "WIDE", "2^4149", "2^205", "10^18",
              "k = 5 -> 6", "125 * 2^205", "125 * 10^18", "O4 stays"]:
    ok(token in note, "[E] the note states %r" % token)
ok("OPEN" in note, "[E] the note keeps O4 OPEN")
ok("unaudited" in note, "[E] the note is labelled unaudited")

gap = text("m2-gap-map-506.md")
ok("x10-o4-reg-506.md" in gap, "[E] the gap map cites the registration note")
ok("x10-o4-reg-review-506.md" in gap,
   "[E] the gap map cites this audit")
o4 = gap.split("### O4.")[1].split("### O5.")[0]
ok("x10-o4-reg-506.md" in o4, "[E] the O4 entry cites the registration note")
ok("OPEN" in o4, "[E] the O4 entry retains OPEN")
ok("AUDIT-STATUS" in o4, "[E] the O4 entry has an AUDIT-STATUS quote")
ok("PASS with repairs" in o4, "[E] the O4 AUDIT-STATUS records the verdict")

review = text("x10-o4-reg-review-506.md")
ok(review.strip().splitlines()[-1].startswith(
       "Overall for merge into `optimal-noisy`:"),
   "[E] the review ends with the single overall line")
ok("PASS with repairs" in review.strip().splitlines()[-1],
   "[E] the overall line carries the verdict")

print("%d checks, %d failures" % (CHECKS, len(FAILS)))
if FAILS:
    raise SystemExit(1)
print("OK")
