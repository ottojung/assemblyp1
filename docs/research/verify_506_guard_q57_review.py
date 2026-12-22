#!/usr/bin/env python3
"""Independent mutation harness for the q57 verifier (#506 milestone 3,
exactly epsilon = 1/20, E43).

This is a *review* artifact, separate from the packet verifier
``verify_506_guard_q57.py``.  It imports the packet verifier, edits the real
sources (the Lean module, the registration list, the E43 gap-map entry and the
note), and records whether each mutation is rejected.

Standard library only, no randomness, no writes to the repository.

The mutations marked ``must`` are statement-level, registration-level or
gap-map-level: a survivor there is a real weakness of the verifier.  The
``probe`` mutations touch note prose that the packet verifier pins only by
markers; survivors are reported, not treated as failures (the q53-q56 reviews
documented the same limitation).
"""

from __future__ import annotations

import importlib.util
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent

spec = importlib.util.spec_from_file_location("v57", HERE / "verify_506_guard_q57.py")
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)

GATE = V.GATE.read_text()
MAIN = V.MAIN.read_text()
GAP = V.MAP.read_text()
NOTE = V.NOTE.read_text()
RAM50 = V.RAM50.read_text()
RAM52 = V.RAM52.read_text()

RESULTS: list[tuple[str, str, bool]] = []


def decl_slice(src: str, name: str, kind: str = "theorem") -> tuple[int, int]:
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + V.NAME_END, src, re.M)
    if not m:
        raise SystemExit(f"{kind} {name} not found")
    nxt = V.NEXT.search(src, m.end())
    return m.start(), (nxt.start() if nxt else len(src))


def mut_decl(src: str, name: str, old: str, new: str, kind: str = "theorem") -> str:
    a, b = decl_slice(src, name, kind)
    chunk = src[a:b]
    pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
    if not pat.search(chunk):
        raise SystemExit(f"mutation source not found in {name}: {old}")
    return src[:a] + pat.sub(lambda _m: new, chunk, count=1) + src[b:]


def mut_text(src: str, old: str, new: str) -> str:
    pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
    if not pat.search(src):
        raise SystemExit(f"mutation source not found: {old}")
    return pat.sub(lambda _m: new, src, count=1)


def in_e43(fn, src: str) -> str:
    blocks = list(re.finditer(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", src, re.M | re.S))
    if len(blocks) != 1:
        raise SystemExit("the E43 entry is not unique")
    b = blocks[0]
    return src[:b.start()] + fn(b.group(0)) + src[b.end():]


def try_mutation(label: str, kind: str, gate=None, main=None, gap=None, note=None,
                 ram50=None, ram52=None) -> None:
    saved = V.CHECKS
    try:
        V.verify(
            GATE if gate is None else gate,
            MAIN if main is None else main,
            GAP if gap is None else gap,
            NOTE if note is None else note,
            RAM50 if ram50 is None else ram50,
            RAM52 if ram52 is None else ram52,
        )
        rejected = False
    except V.Fail:
        rejected = True
    finally:
        V.CHECKS = saved
    RESULTS.append((kind, label, rejected))


# --- statement-level Lean mutations (must be rejected) ---------------------
try_mutation("ceilLog2_lt_two_log: + 1 dropped", "must",
             gate=mut_decl(GATE, "ceilLog2_lt_two_log",
                           "2 * Real.log (L : ℝ) + 1", "2 * Real.log (L : ℝ)"))
try_mutation("eight_e15_le_two_pow: 8 * 10^15 -> 7 * 10^15", "must",
             gate=mut_decl(GATE, "eight_e15_le_two_pow",
                           "8 * 10 ^ 15 ≤ 2 ^ c", "7 * 10 ^ 15 ≤ 2 ^ c"))
try_mutation("eight_e7_le: 8 * 10^7 -> 8 * 10^6", "must",
             gate=mut_decl(GATE, "eight_e7_le",
                           "(8 * 10 ^ 7 : ℝ)", "(8 * 10 ^ 6 : ℝ)"))
try_mutation("ceilLog2_lt_two_log: hL 2 -> 1", "must",
             gate=mut_decl(GATE, "ceilLog2_lt_two_log", "(hL : 2 ≤ L)", "(hL : 1 ≤ L)"))
try_mutation("gate_arg_le: hu 3 -> 2", "must",
             gate=mut_decl(GATE, "gate_arg_le", "(hu : 3 ≤ u)", "(hu : 2 ≤ u)"))
try_mutation("gate_of_feasible_sample: N -> N + 1", "must",
             gate=mut_decl(GATE, "gate_of_feasible_sample",
                           "Feasible5 L L N ((1 / 2 : ℝ) ^ u)",
                           "Feasible5 L L (N + 1) ((1 / 2 : ℝ) ^ u)"))
try_mutation("eight_e7_le: 53 <= c -> 52 <= c", "must",
             gate=mut_decl(GATE, "eight_e7_le", "(hc : 53 ≤ c)", "(hc : 52 ≤ c)"))
try_mutation("shift_fiftyTwo_not_enough: 2^52 -> 2^53", "must",
             gate=mut_decl(GATE, "shift_fiftyTwo_not_enough", "2 ^ 52", "2 ^ 53"))
try_mutation("gate_of_sample_bound_shift: hL 2 -> 3", "must",
             gate=mut_decl(GATE, "gate_of_sample_bound_shift",
                           "(hL : 2 ≤ L)", "(hL : 3 ≤ L)"))
try_mutation("gate_of_sample_bound: 2^200 -> 2^201", "must",
             gate=mut_decl(GATE, "gate_of_sample_bound", "2 ^ 200", "2 ^ 201"))
try_mutation("gate_of_sample_bound_53: 2^53 -> 2^52", "must",
             gate=mut_decl(GATE, "gate_of_sample_bound_53", "2 ^ 53", "2 ^ 52"))
try_mutation("gate_of_feasible_sample: hn <= n -> <= n + 1", "must",
             gate=mut_decl(GATE, "gate_of_feasible_sample",
                           "(hn : 2 ^ 200 * N ≤ n)", "(hn : 2 ^ 200 * N ≤ n + 1)"))
try_mutation("gate_of_nstar5: Nstar5 L L -> Nstar5 L (L + 1)", "must",
             gate=mut_decl(GATE, "gate_of_nstar5",
                           "Nstar5 L L ((1 / 2 : ℝ) ^ u)",
                           "Nstar5 L (L + 1) ((1 / 2 : ℝ) ^ u)"))
try_mutation("gateFacts_of_feasible_sample: u -> u + 1", "must",
             gate=mut_decl(GATE, "gateFacts_of_feasible_sample",
                           "GateFacts n L u", "GateFacts n L (u + 1)"))
try_mutation("gate_not_implied_by_lower_alone: false -> true", "must",
             gate=mut_decl(GATE, "gate_not_implied_by_lower_alone",
                           "gate L u n = false", "gate L u n = true"))
try_mutation("rename gate_of_sample_bound_shift -> gate_of_sample_bound'", "must",
             gate=GATE.replace("gate_of_sample_bound_shift", "gate_of_sample_bound'"))

# --- registration mutations (must be rejected) ----------------------------
try_mutation("registration: nstar5 #print axioms -> #check", "must",
             main=mut_text(MAIN,
                           "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_nstar5",
                           "#check AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_nstar5"))
try_mutation("registration: feasible_sample line duplicated", "must",
             main=MAIN + "\n#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_feasible_sample\n")

# --- gap-map mutations (must be rejected) ---------------------------------
try_mutation("gap map: STATUS says E43 is proved", "must",
             gap=in_e43(lambda b: b.replace("E43 stays OPEN, but", "E43 is proved, but", 1), GAP))
try_mutation("gap map: AUDIT re-pointed to q55 review", "must",
             gap=in_e43(lambda b: re.sub(r"^AUDIT: .*$",
                                        "AUDIT: [lean-506-guard-q55-review-506.md](lean-506-guard-q55-review-506.md) §Overall",
                                        b, count=1, flags=re.M), GAP))
try_mutation("gap map: second STATUS line added", "must",
             gap=in_e43(lambda b: b.replace("STATUS: <<", "STATUS: <<duplicate>>\nSTATUS: <<", 1), GAP))

# --- note prose probes (survivors reported, not failures) -----------------
try_mutation("note: packet base 295d2249 -> 295d2248", "probe",
             note=mut_text(NOTE, "`295d2249` at the packet commit", "`295d2248` at the packet commit"))
try_mutation("note: merge base aaa2d3ed -> aaa2d3ec", "probe",
             note=mut_text(NOTE, "`aaa2d3ed` in `2dd1157f`", "`aaa2d3ec` in `2dd1157f`"))
try_mutation("note: 2^200 -> 2^201 in the ledger", "probe",
             note=mut_text(NOTE, "the margin at `2^200` is", "the margin at `2^201` is"))
try_mutation("note: general-B correction reverted (NstarLB_le -> NstarLB_lt)", "probe",
             note=mut_text(NOTE, "feasible5_NstarLB_le", "feasible5_NstarLB_lt"))
try_mutation("note: kernel-checked lower bound -> upper bound", "probe",
             note=mut_text(NOTE, "kernel-checked two-defect lower bound",
                           "kernel-checked two-defect upper bound"))
try_mutation("note: 9373 jobs -> 9372", "probe",
             note=mut_text(NOTE, "`Build completed successfully (9373 jobs)`",
                           "`Build completed successfully (9372 jobs)`"))


def main() -> int:
    must = [r for r in RESULTS if r[0] == "must"]
    probes = [r for r in RESULTS if r[0] == "probe"]
    survivors = [(k, label) for k, label, rejected in RESULTS if not rejected]
    for kind, label, rejected in RESULTS:
        print(("rejected  " if rejected else "SURVIVED  ") + f"[{kind}] {label}")
    print()
    print(f"OK: {len(RESULTS)} mutations tried, {len(RESULTS) - len(survivors)} rejected, "
          f"{len(survivors)} survived")
    must_survivors = [(k, l) for k, l in survivors if k == "must"]
    if must_survivors:
        print("FAIL: statement-level, registration-level or gap-map mutation survived")
        return 1
    print(f"     ({len(must)} statement/registration/gap-map mutations all rejected; "
          f"{len(probes)} note prose probes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
