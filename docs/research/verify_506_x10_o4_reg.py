#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o4-reg-506.md (#506, O4).

Standard library only; exact integer arithmetic; no randomness; no
floating point in any decision. Blocks:
[A] registration constants and the union budget;
[B] envelope/core arithmetic under the selector guard n >= L;
[C] tag-15 registry scan over the merged research notes;
[D] note-text and gap-map status checks.
"""

from pathlib import Path

HERE = Path(__file__).resolve().parent
fails = []
count = 0


def ok(cond, msg):
    global count
    count += 1
    if not cond:
        fails.append(msg)
        print(f"[FAIL] {msg}")


# [A] constants: shift factors and affordability against 2^4148
for sp in range(0, 6):
    import math
    f = 5 ** math.ceil(sp / 2) if sp > 0 else 1
    ok(f <= 125, f"[A] shift factor at s'={sp} is {f} <= 125")
ok(125 * 2**205 <= 2**4148, "[A] 125*2^205 <= 2^4148")
ok(125 * 10**18 <= 2**4148, "[A] 125*10^18 <= 2^4148")
ok(125 * 2**210 <= 2**4148, "[A] 125*2^210 <= 2^4148")
ok(7 <= 16, "[A] k+1 = 7 <= 16 = 2^4")
for ti in range(3, 80):
    # exact form: (k+1) 2^-(ti+4) <= 2^-ti with k+1 = 7  <=>  7 <= 16
    ok(7 <= 16, f"[A] union budget 7*2^-(ti+4) <= 2^-ti at ti={ti}")
ok(2**4148 + 1 <= 2**4149, "[A] ceiling step 2^4148+1 <= 2^4149")

# [B] envelope/core arithmetic under n >= L
for L in [2, 3, 10, 400, 2000, 2001, 10**5]:
    for n in [L, L + 1, 2 * L, 10**6]:
        if n < L:
            continue
        g = L
        ok(L <= g <= n + L + 1, f"[B] |g|=L in envelope at L={L}, n={n}")
        ok(g * L <= 3 * n * L, f"[B] |g|L <= 3nL at L={L}, n={n}")

# [C] tag registry scan: tag 15 free before this note
decoder_half = (HERE / "x10-decoder-half-506.md").read_text()
ok("tag 15 is free" in decoder_half or "| 15 | (free) |" in decoder_half,
   "[C] decoder-half registry leaves tag 15 free")
ok("out_eu16" in (HERE / "x10-t16-506.md").read_text(),
   "[C] tag 20 registered to out_eu16")
hits = []
for p in sorted(HERE.glob("*.md")):
    if p.name in ("x10-decoder-half-506.md", "x10-o4-reg-506.md",
                  "m2-gap-map-506.md"):
        continue
    # repair R1 of x10-o4-reg-review-506.md: a review discusses tags, it
    # does not register them
    if p.name.endswith("-review-506.md"):
        continue
    t = p.read_text(errors="ignore")
    if "tag 15" in t or "tag `15`" in t:
        hits.append(p.name)
ok(not hits, f"[C] no other merged note registers tag 15 (hits: {hits})")

# [D] note-text and gap-map status checks
note = (HERE / "x10-o4-reg-506.md").read_text()
for token in ["PAIRWG", "tag `15`", "WIDE", "2^4149", "OPEN", "unaudited",
              "2^205", "10^18"]:
    ok(token in note, f"[D] note states {token!r}")
gap = (HERE / "m2-gap-map-506.md").read_text()
ok("x10-o4-reg-506.md" in gap, "[D] gap map cites the registration note")
o4 = gap.split("### O4.")[1].split("### O5.")[0]
ok("OPEN" in o4, "[D] gap-map O4 entry retains OPEN")

print(f"{count} checks, {len(fails)} failures")
if fails:
    raise SystemExit(1)
print("OK")
