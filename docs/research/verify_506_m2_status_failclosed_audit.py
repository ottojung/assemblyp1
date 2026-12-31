#!/usr/bin/env python3
"""Mechanical checks for m2-status-failclosed-audit-506.md (stdlib only).

Checks audit-note structure/markers and cross-checks key cited facts against
local source files and the audited git commit. Does NOT check mathematics.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

MUTATE = "--mutate" in sys.argv
N_CHECKS = 0
FAILS: list[str] = []


def check(cond: bool, msg: str) -> None:
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def has(text: str, needle: str) -> bool:
    if MUTATE and needle == "PASS (audit)":
        return False
    return needle in text


def git(*args: str) -> str:
    r = subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True)
    return r.stdout


ROOT = Path(__file__).resolve().parents[2]
AUDIT = ROOT / "docs/research/m2-status-failclosed-audit-506.md"
check(AUDIT.exists(), "audit note exists")
audit = read(AUDIT) if AUDIT.exists() else ""

for heading in [
    "# Independent audit: M2 fail-closed status note (#506, exactly `epsilon = 1/20`)",
    "## 0. Scope lock",
    "## 1. Packet contents and commit hygiene",
    "## 2. Verifier run",
    "## 3. U(a) cross-check against merged evidence",
    "## 4. U(b) cross-check against merged evidence",
    "## 5. No-closure / overclaim check",
    "## 6. Evidence boundary note",
    "## 7. Verdict",
    "## 8. Evidence / commands",
]:
    check(has(audit, heading), f"audit has section: {heading}")

for needle in [
    "PASS (audit)",
    "no M2 closure claim",
    "no closure/overclaim",
    "1ce0a28cc7b3bff05d1fdabbf3e744d9cc0ee8ff",
    "origin/optimal-noisy` at `6950bc2d8`",
    "exactly `epsilon = 1/20`",
    "U(a) ∩ R0 = P_L \\ (H_NP0 ∪ H_FM ∪ H_V ∪ H_ACAG^bal ∪ A_dag ∪ H_R1 ∪ {k* <= 15} ∪ E_16 ∪ E_9 ∪ Fold ∪ {a^{L-1} c})",
    "Family II spread as `beta(f_*) > 2.09 x 10^7`",
    "conservative",
    "OK: 101 checks passed",
]:
    check(has(audit, needle), f"audit contains marker: {needle[:80]}")

# Cited source files exist.
for rel in [
    "docs/research/joint-input-linear-goal-506.md",
    "docs/research/list-completeness-map-v2-506.md",
    "docs/research/list-completeness-map-v2-506-review.md",
    "docs/research/contest-residuals-beyond-506.md",
    "docs/research/bl-contest-residual-506.md",
    "docs/research/near-twin-residual-506.md",
    "docs/research/m2-uab-status-506.md",
    "docs/research/m2-uab-refresh2-506.md",
    "docs/research/m2-gap-map-506.md",
    "docs/research/bl-balanced-logclose-contest-residual-506.md",
    "docs/research/bl-balanced-neartwin-contest-residual-506.md",
    "docs/research/bl-balanced-highp-meter-506.md",
    "docs/research/m2-status-failclosed-audit-506.md",
    "docs/research/verify_506_m2_status_failclosed_audit.py",
]:
    check((ROOT / rel).exists(), f"cited file exists: {rel}")

# Source cross-checks: key formulas/claims exist in cited sources.
v2 = read(ROOT / "docs/research/list-completeness-map-v2-506.md")
for needle in [
    "U(a) ∩ R0 = P_L \\ ( H_NP0 ∪ H_FM ∪ H_V ∪ H_ACAG^bal ∪ A_dag ∪ H_R1 ∪ {k* <= 15} ∪ E_16 ∪ E_9 ∪ Fold ∪ {a^{L-1} c} ),",
    "U(a) ∩ band = { S in C_506 : L < h < 2L, dmin(S) < tau_W(L) }",
    "U(a) ∩ {2L <= h < K} = { S in C_506 : 2L <= h < K, dmin(S) < min(tau_LW(L, h), tier(L)) } \\ ( H_RMs ∪ H_RMm ),",
    "U(a) ∩ R3 = (R3 ∩ C_506) \\ (H7^{<=19} ∪ arms ∪ H_LAP ∪ H_LW ∪ H_RMs ∪ H_RMm)",
    "No explicit band truth at `L >= 400` outside every row is on record",
    "No named open witness in `R3` is on record",
    "nonempty at `h = L` (proved) and at `2L <= h < K` (numerical membership)",
]:
    check(needle in v2, f"v2 map contains: {needle[:70]}")

cr = read(ROOT / "docs/research/contest-residuals-beyond-506.md")
for needle in ["L_cp(C,k) := (1 - 10^-6)(1 - 1/C) * C / R(k)", "obstruction-shaped", "Family I", "Family II", "Theorem R"]:
    check(needle in cr, f"contest-residuals-beyond contains: {needle}")

bl = read(ROOT / "docs/research/bl-contest-residual-506.md")
for needle in ["d_log(L) := ln(L/0.40)/1.255", "tau_*(L)", "beta(g,S) > 0.40", "4^L (L + 1) > n"]:
    check(needle in bl, f"bl-contest-residual contains: {needle}")

nt = read(ROOT / "docs/research/near-twin-residual-506.md")
for needle in ["g0 = gcd(|S|, |g|) < sqrt(L/5.5 x 10^8)", "k(S, g) <= g0", "N = L - k + 1 > L (1 - 2 x 10^-9)", "beta(f_*) > 2.1 x 10^7 g0^2 (1 - 2 x 10^-9) - 1"]:
    check(needle in nt, f"near-twin-residual contains: {needle}")

# Packet commit exists and has expected properties.
try:
    meta = git("log", "-1", "--format=%H%n%an%n%ae%n%cn%n%ce%n%s", "1ce0a28cc7b3bff05d1fdabbf3e744d9cc0ee8ff")
    lines = meta.strip().splitlines()
    check(lines[0].startswith("1ce0a28cc"), "packet commit hash")
    check(lines[1] == "Otto Jung" and lines[2] == "otto.jung@vauplace.com", "packet author is Otto Jung")
    check(lines[3] == "Otto Jung" and lines[4] == "otto.jung@vauplace.com", "packet committer is Otto Jung")
    check("M2 fail-closed status" in lines[5], "packet subject mentions M2 fail-closed status")
    body = git("log", "-1", "--format=%B", "1ce0a28cc7b3bff05d1fdabbf3e744d9cc0ee8ff")
    check("Co-authored-by:" in body, "packet has co-author trailer")
    files = git("show", "--name-only", "--format=", "1ce0a28cc7b3bff05d1fdabbf3e744d9cc0ee8ff").strip().splitlines()
    check(files == ["docs/research/m2-status-failclosed-506.md", "docs/research/verify_506_m2_status_failclosed.py"], "packet changes exactly the two expected files")
    # Signature status (best effort): accept G/U depending on local key trust.
    sig = git("log", "-1", "--format=%G?", "1ce0a28cc7b3bff05d1fdabbf3e744d9cc0ee8ff").strip()
    check(sig in {"G", "U"}, f"packet commit is signed (got {sig!r})")
except Exception as e:
    check(False, f"git inspection failed: {e}")

# Packet note in commit contains no-closure markers.
try:
    pkt = git("show", "1ce0a28cc7b3bff05d1fdabbf3e744d9cc0ee8ff:docs/research/m2-status-failclosed-506.md")
    for needle in [
        "fail-closed bookkeeping snapshot; no new theorem, no closure claim, no label change",
        "milestone 2 is not claimed closed",
        "Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`",
    ]:
        check(needle in pkt, f"packet note contains: {needle[:70]}")
except Exception as e:
    check(False, f"git show packet note failed: {e}")

if FAILS:
    print(f"FAIL: {len(FAILS)} checks failed / {N_CHECKS} total")
    for f in FAILS:
        print(" -", f)
    sys.exit(1)

print(f"OK: {N_CHECKS} checks passed")
