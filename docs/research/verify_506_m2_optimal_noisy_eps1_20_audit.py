#!/usr/bin/env python3
"""Independent audit checks for m2-optimal-noisy-eps1-20-506.md (#506 M2).

This is an audit verifier (separate from the packet verifier). It checks:
- the packet's core claims against the cited source notes (string/structure
  consistency, not just presence in the source map alone);
- the finite arithmetic (SPREAD2 parameters, C_LO(39), budget row);
- scope-lock compliance markers and the absence of closure/overclaim claims;
- local link resolution for the note and this audit note.

Standard library only; `python3 -I` compatible.
"""
from __future__ import annotations

from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
NOTE = HERE / "m2-optimal-noisy-eps1-20-506.md"
AUDIT = HERE / "m2-optimal-noisy-eps1-20-506-audit.md"
MAP = HERE / "list-completeness-map-v2-506.md"
TOUR = HERE / "length-ordered-tournament-506.md"
M2PLUGIN = HERE / "m2-plugin-506.md"
SCOPE = HERE / "joint-input-linear-goal-506.md"

checks = 0
fails = []


def check(cond: bool, msg: str) -> None:
    global checks
    checks += 1
    if not cond:
        fails.append(msg)


note = NOTE.read_text(encoding="utf-8")
audit = AUDIT.read_text(encoding="utf-8") if AUDIT.exists() else ""
source = MAP.read_text(encoding="utf-8")
tour = TOUR.read_text(encoding="utf-8")
plugin = M2PLUGIN.read_text(encoding="utf-8")
scope = SCOPE.read_text(encoding="utf-8")

# [A] scope lock / no closure / no overclaim
check("exactly epsilon = 1/20" in note.lower() or "Exactly epsilon = 1/20" in note,
      "[A] note missing exact epsilon=1/20 scope")
check("No closure of milestone 2" in note, "[A] note missing explicit no-closure statement")
check("unconditional milestone is not claimed" in note.lower(),
      "[A] note missing unconditional-not-claimed statement")
check("No Lean proof" in note, "[A] note missing no-Lean-proof statement")
check("no general lower bound" in note.lower(), "[A] note missing no-general-lower-bound statement")
# no forbidden positive closure claims
for bad in [
    "milestone 2 is closed",
    "milestone 2 is solved",
    "unconditionally solves milestone 2",
    "proves milestone 2 for all",
]:
    check(bad not in note.lower(), f"[A] forbidden closure/overclaim phrase present: {bad!r}")
# scope parameters
check("neither `h` nor `B`" in note, "[A] missing neither h nor B")
check("O(nL)" in note, "[A] missing O(nL)")
check("n >= 1" in note, "[A] missing n >= 1")
check("0 < delta <= 1/8" in note, "[A] missing delta range")
check("B >= L" in note, "[A] missing B >= L")
norm_note = " ".join(note.split())
check("primitive circular" in note and "singleton own-length `L`-spectrum fibre" in note,
      "[A] missing singleton-fibre scope phrase")
check("iid uniform-start oriented reads of common length `L`" in norm_note,
      "[A] missing read-model scope phrase")

# [B] source consistency: F_min row list and k
def norm_dashes(s: str) -> str:
    return s.replace("\u2013", "-").replace("\u2014", "-")

row_pat = "rows 1-15, 19-25, 27, 29-40, 42, 44-46"
row_pat_note = "rows `1-15, 19-25, 27, 29-40, 42, 44-46`"
check(row_pat in norm_dashes(source), "[B] F_min row list not found in source map")
check((row_pat in norm_dashes(note)) or (row_pat_note in norm_dashes(note)),
      "[B] F_min row list not found in packet note")
check("`k = 39`" in source, "[B] k=39 not found in source")
check("`k = 39`" in note, "[B] k=39 not found in packet note")
check("35 distinct algorithms, counting the `R3` branch once" in note,
      "[B] 35-distinct/R3-once caveat missing")

# [C] source consistency: Theorem M2-C key conditions
# Use normalized whitespace for the probability phrase because the note
# wraps it across lines.
for needle in [
    "For every `L >= 2`, `B >= L`, `0 < delta <= 1/8`",
    "every `S in C_506(L)` with `|S| <= B`",
    "n >= C N*(B, L, delta)",
    "S notin U(a) \u222a U(b)(n, delta)",
    "outputs a rotation of `S` with probability at least `1 - delta`",
    "worst-case `O(nL)` word-RAM work for `n >= 1` (`O(nL + L)` at `n = 0`)",
    "receives only `n`, `L`, `delta` and the reads",
]:
    src_hay = " ".join(source.split())
    note_hay = " ".join(note.split())
    check(needle in src_hay, f"[C] Theorem M2-C phrase missing from source: {needle[:60]}")
    check(needle in note_hay, f"[C] Theorem M2-C phrase missing from packet: {needle[:60]}")

# [D] constants
# independent arithmetic
c_lo_39 = 175 * 10**11 * 39  # 1.75e13 * 39
check(c_lo_39 == 6825 * 10**11, "[D] arithmetic: 1.75e13*39 != 6.825e14")
check("C_LO(39) = 6.825 x 10^14" in source, "[D] C_LO(39) value missing from source")
check("C_LO(39) = 6.825 x 10^14" in note, "[D] C_LO(39) value missing from note")
check("0.8279 delta" in source, "[D] LO-F budget missing from source")
check("0.8279 delta" in note, "[D] LO-F budget missing from note")
check(">= 18 x 2^4140 + 1" in source, "[D] C lower bound missing from source")
check("C >= 18 x 2^4140 + 1" in note, "[D] C lower bound missing from note")
# table row check
check("| 39 (reduced) | 79.5120 | 4.5928 | 18.371 | 0.8279 | `6.825 x 10^14` |" in source,
      "[D] source table row for k=39 missing/mismatched")

# [E] row-range caveat discrepancy (audit finding)
# source constant caveat uses rows 19-24 and 29 for F_min; packet says 17-24 and 29.
source_caveat = "equality unless a judgement-level constant of rows 19-24 and 29 is larger, or `K_M > 2^4123`"
packet_caveat = "equality unless one of the judgement-level constants of rows 17-24 and 29 exceeds `2^4140`, or `K_M > 2^4123`"
check(source_caveat in norm_dashes(" ".join(source.split())), "[E] expected source constant caveat not found")
check(packet_caveat in norm_dashes(" ".join(note.split())),
      "[E] expected packet constant caveat not found")
# record the discrepancy as a checked finding (present, so audit must mention it)
check(("rows 17-24 and 29" in norm_dashes(" ".join(note.split()))) and ("rows 19-24 and 29" in norm_dashes(" ".join(source.split()))),
      "[E] row-range discrepancy not detected as expected")

# [F] SPREAD2 independent arithmetic
L = 262147
k = 55
tau0 = 2901
x1 = 131000

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True

check(is_prime(L), f"[F] L={L} not prime")
j = 0
while 5 ** (j + 1) <= 4 ** (j + 1) * L:
    j += 1
check(j == k, f"[F] klog({L})={j} != {k}")
# tau_0 is the SPREAD2 shift parameter (2901) as stated in source; no formula claimed.
check(tau0 == 2901, f"[F] tau_0 != 2901 ({tau0})")
check(2 <= x1 <= L - 2, "[F] x1 out of range")
word = "C" + "A" * (x1 - 1) + "C" + "A" * (L - x1 - 1)
check(len(word) == L, "[F] SPREAD2 word length mismatch")
check(word.count("C") == 2 and word.count("A") == L - 2, "[F] SPREAD2 word composition mismatch")
check(len(set(word)) > 1, "[F] SPREAD2 word constant")
# source/packet carry the same parameters
for label, txt in [("source", source), ("note", note)]:
    check(f"L = {L}" in txt, f"[F] L missing from {label}")
    check(f"k = {k}" in txt, f"[F] k missing from {label}")
    check(f"tau_0 = {tau0}" in txt, f"[F] tau_0 missing from {label}")
    check(f"x1 = {x1}" in txt, f"[F] x1 missing from {label}")
check("S = C A^{x1 - 1} C A^{L - x1 - 1}" in note, "[F] word form missing from note")
check("S = C A^{x1 - 1} C A^{L - x1 - 1}" in source, "[F] word form missing from source")

# [G] U(a)/U(b) claims match source
check("`SPREAD2` (proved)" in source, "[G] SPREAD2 proved not in source")
check("`SPREAD2` (proved)" in note, "[G] SPREAD2 proved not in note")
ua_members = "`SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P`"
check(ua_members in source, "[G] U(a) numerical member list missing from source")
check(ua_members in note, "[G] U(a) numerical member list missing from note")
check("lies beyond `2^4137.8` letters" in source, "[G] U(b) bound missing from source")
check("lies beyond `2^4137.8` letters" in note, "[G] U(b) bound missing from note")
check("not excluded" in source.lower(), "[G] source missing not-excluded for U(b)")

# [H] cited supporting facts exist in cited files
check("**Lemma 2 (the two facts).**" in tour, "[H] Lemma 2 missing from tournament note")
check("Two-point bound in the class of the true length" in tour, "[H] Lemma 2(c) missing from tournament note")
check("Lemma 1 (monotonicity)." in plugin, "[H] Lemma 1 missing from m2-plugin")
check("N*(B,L,delta) <= N*(B',L,delta)" in plugin, "[H] monotonicity in B missing from m2-plugin")

# [I] local links resolve
link_re = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
for name, txt in [("note", note), ("audit", audit)]:
    for m in link_re.finditer(txt):
        target = m.group(1).strip()
        if not target or target.startswith(("http://", "https://", "mailto:")) or target.startswith("#"):
            continue
        p = (HERE / target.split("#", 1)[0].split("?", 1)[0]).resolve()
        check(p.exists(), f"[I] broken local link in {name}: {target}")

# [J] audit note has verdict and records discrepancy
check("Verdict: PASS" in audit or "Verdict: FAIL" in audit, "[J] audit missing Verdict line")
check("R-M2OPT-1" in audit, "[J] audit missing R-M2OPT-1 finding")
check("rows 17-24" in audit and "rows 19" in audit, "[J] audit missing row-range discussion")

if fails:
    for f in fails:
        print(f"FAIL: {f}")
    print(f"{checks} checks, {len(fails)} failures")
    sys.exit(1)
print(f"OK: {checks} checks passed")
