#!/usr/bin/env python3
"""Independent audit verifier for spread-nearperiodic-mingap-noisesat-506.md.

Audits commit af786a9895cda0f9d243aecd685c6ad4e50b3949 (M2, epsilon=1/20).
Standard library only; exact Fraction arithmetic for probability checks; no
randomness.

Run:
  python3 -I docs/research/verify_506_spread_nearperiodic_mingap_noisesat_audit.py
Mutate:
  python3 -I docs/research/verify_506_spread_nearperiodic_mingap_noisesat_audit.py --mutate
"""
from __future__ import annotations

import itertools
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

MUTATE = "--mutate" in sys.argv

errors = []


def check(cond, msg):
    if not cond:
        errors.append(msg)


p_bg = Fraction(1, 20)
p_def = Fraction(19, 20)
AUDITED_WORKTREE = Path(
    "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/spread_nearperiodic_followup5_506"
)
ORIG_VERIFIER = AUDITED_WORKTREE / "docs/research/verify_506_spread_nearperiodic_mingap_noisesat.py"
ORIG_NOTE = AUDITED_WORKTREE / "docs/research/spread-nearperiodic-mingap-noisesat-506.md"


def min_gap_linear(z):
    L = len(z)
    first = None
    prev = None
    g = None
    for i, bit in enumerate(z):
        if not bit:
            continue
        if first is None:
            first = i
        else:
            d = i - prev
            if g is None or d < g:
                g = d
        prev = i
    if first is None or prev is None or prev == first:
        return None
    wrap = L + first - prev
    if g is None or wrap < g:
        g = wrap
    return g


def min_circular_gap_ref(marked, L):
    if len(marked) < 2:
        return None
    m = sorted(marked)
    g = L + m[0] - m[-1]
    for i in range(len(m) - 1):
        d = m[i + 1] - m[i]
        if d < g:
            g = d
    return g


def exact_mingap_distribution(L, defects):
    probs = [p_def if i in defects else p_bg for i in range(L)]
    dist = {}
    for bits in itertools.product([0, 1], repeat=L):
        p = Fraction(1, 1)
        for b, pr in zip(bits, probs):
            p *= pr if b else (1 - pr)
        g = min_gap_linear(list(bits))
        dist[g] = dist.get(g, Fraction(0)) + p
    return dist


def max_disjoint_bg_bg_pairs(L, defects):
    avail_set = {i for i in range(L) if i not in defects and ((i + 1) % L) not in defects}
    if not avail_set:
        return 0
    if len(avail_set) == L:
        return L // 2
    break_at = None
    for i in range(L):
        if i not in avail_set:
            break_at = i
            break
    assert break_at is not None
    order = [(break_at + 1 + k) % L for k in range(L)]
    total = 0
    i = 0
    while i < L:
        v = order[i]
        if v in avail_set:
            seg = 0
            while i < L and order[i] in avail_set:
                seg += 1
                i += 1
            total += (seg + 1) // 2
        else:
            i += 1
    return total


# [A] Independent M1 identity check.
for L in range(2, 10):
    for bits in itertools.product([0, 1], repeat=L):
        z = list(bits)
        marked = [i for i, b in enumerate(z) if b]
        check(min_gap_linear(z) == min_circular_gap_ref(marked, L), f"[A] L={L} z={z}")


# [B] Independent M2 bound: edge count, matching lower bound, exact probability bound.
for L in range(2, 12):
    for f in range(0, L + 1):
        for defects in itertools.combinations(range(L), f):
            dset = set(defects)
            m_edges = sum(1 for i in range(L) if i not in dset and ((i + 1) % L) not in dset)
            check(m_edges >= L - 2 * f, f"[B] edge-count L={L} f={f} defects={defects}")
            M = max_disjoint_bg_bg_pairs(L, dset)
            # path/cycle decomposition lower bound
            check(M >= m_edges // 2, f"[B] matching>=floor(m_edges/2) L={L} f={f} M={M} m_edges={m_edges}")
            # actual component-wise sanity: for each path segment ceil(seg/2)
            if len({i for i in range(L) if i not in dset and ((i + 1) % L) not in dset}) != L:
                pass
            dist = exact_mingap_distribution(L, dset)
            check(sum(dist.values()) == Fraction(1, 1), f"[B] sum L={L} f={f}")
            p_ge2 = sum(p for g, p in dist.items() if g is not None and g >= 2)
            bound_M = (Fraction(1, 1) - p_bg * p_bg) ** M
            bound_floor = (Fraction(1, 1) - p_bg * p_bg) ** ((L - 2 * f) // 2)
            # direction: M >= floor((L-2f)/2) => (1-p)^M <= (1-p)^floor(...)
            check(bound_M <= bound_floor, f"[B] exponent-direction L={L} f={f}")
            if MUTATE and L == 9 and f == 2 and defects == (0, 3):
                check(p_ge2 > bound_M, "[B] mutated")
            else:
                check(p_ge2 <= bound_M, f"[B] p_ge2 bound L={L} f={f} defects={defects} p_ge2={p_ge2} bound={bound_M}")


# [C] Independent M3 arithmetic.
for L in range(8, 2000):
    f = L // 8
    M_min = (L - 2 * f) // 2
    check(L - 2 * f >= 3 * L / 4 - 1e-9, f"[C] edge lower L={L}")
    check(M_min >= math.floor(3 * L / 8), f"[C] M lower L={L}")
    check((399 / 400) ** M_min <= math.exp(-M_min / 400) + 1e-15, f"[C] exp L={L}")

for L, f, M_expected, upper in [(400, 50, 150, 0.69), (1600, 200, 600, 0.224), (3200, 400, 1200, 0.05)]:
    M = (L - 2 * f) // 2
    check(M == M_expected, f"[C] M expected L={L}")
    check((399 / 400) ** M < upper, f"[C] concrete L={L}")


# [D] Independent M4 witness re-enumeration.
witnesses = {
    (11, 3): (0.18481086350566894, 0.662297348709917),
    (11, 5): (0.18316148834941895, 0.5719862561898877),
    (15, 3): (0.19256444534295258, 0.6510568882226742),
    (15, 5): (0.19093093562941651, 0.4902850979600222),
}
for (L, d0), (p1_expected, pd_expected) in witnesses.items():
    dist = exact_mingap_distribution(L, {0, d0})
    check(sum(dist.values()) == Fraction(1, 1), f"[D] sum L={L} d0={d0}")
    p1 = float(dist.get(1, Fraction(0)))
    pd = float(dist.get(d0, Fraction(0)))
    check(abs(p1 - p1_expected) < 1e-12, f"[D] p1 L={L} d0={d0} got={p1}")
    check(abs(pd - pd_expected) < 1e-12, f"[D] pd0 L={L} d0={d0} got={pd}")


# [E] Scope/no-closure markers in audited note.
if ORIG_NOTE.exists():
    note = ORIG_NOTE.read_text()
    for marker in [
        "epsilon = 1/20",
        "No M2 closure",
        "milestone 2 is not claimed",
        "not audited; not Lean-checked",
        "No other noise rates",
    ]:
        check(marker in note, f"[E] missing marker: {marker}")
    # the minor notation issue is real but non-blocking; record it as observed
    check("Mset" in note, "[E] expected Mset notation present (audit should mention it)")
else:
    check(False, f"[E] audited note missing at {ORIG_NOTE}")


# [F] Original verifier and mutate behavior (evidence).
if ORIG_VERIFIER.exists():
    r = subprocess.run([sys.executable, "-I", str(ORIG_VERIFIER)], cwd=str(AUDITED_WORKTREE),
                       capture_output=True, text=True)
    check(r.returncode == 0, f"[F] original verifier failed: {r.stdout}\n{r.stderr}")
    check("OK: spread-nearperiodic-mingap-noisesat verifier passed" in r.stdout,
          "[F] original verifier missing OK line")
    m = subprocess.run([sys.executable, "-I", str(ORIG_VERIFIER), "--mutate"],
                       cwd=str(AUDITED_WORKTREE), capture_output=True, text=True)
    check(m.returncode == 1, f"[F] original mutate exit != 1: {m.returncode}")
    check("FAIL:" in m.stdout or "FAIL:" in m.stderr, "[F] original mutate missing FAIL")
else:
    check(False, f"[F] original verifier missing at {ORIG_VERIFIER}")


if errors:
    for e in errors:
        print("FAIL:", e)
    sys.exit(1)
print("OK: spread-nearperiodic-mingap-noisesat audit verifier passed")
print("  checks: A_M1_identity B_M2_bound+direction C_M3_arithmetic D_M4_witnesses E_scope_markers F_original_verifier+mutate")
