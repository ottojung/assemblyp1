#!/usr/bin/env python3
"""Independent mutation harness for the q56 verifier (#506 milestone 3,
exactly epsilon = 1/20, E43).

This is a *review* artifact, separate from the packet verifier
``verify_506_guard_q56.py``.  It imports the packet verifier, edits the real
sources (the Lean module, the registration list, the E43 gap-map entry and the
note), and records whether each mutation is rejected.

Standard library only, no randomness, no writes to the repository.

The mutations marked ``must`` are statement-level or registration-level: a
survivor there is a real weakness of the verifier.  The ``probe`` mutations
touch note prose that the packet verifier pins only by markers; survivors are
reported, not treated as failures (the q53, q54 and q55 reviews documented the
same limitation).
"""

from __future__ import annotations

import importlib.util
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent

spec = importlib.util.spec_from_file_location("v56", HERE / "verify_506_guard_q56.py")
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)

RAM52 = V.RAM52.read_text()
MAIN = V.MAIN.read_text()
GAP = V.MAP.read_text()
NOTE = V.NOTE.read_text()

RESULTS: list[tuple[str, str, bool]] = []


def decl_slice(src: str, name: str, kind: str = "theorem") -> tuple[int, int]:
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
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


def try_mutation(label: str, kind: str, ram52=None, main=None, gap=None, note=None) -> None:
    saved = V.CHECKS
    try:
        V.verify(
            RAM52 if ram52 is None else ram52,
            MAIN if main is None else main,
            GAP if gap is None else gap,
            NOTE if note is None else note,
        )
        rejected = False
    except V.Fail:
        rejected = True
    finally:
        V.CHECKS = saved
    RESULTS.append((kind, label, rejected))


# --- statement-level Lean mutations (must be rejected) ---------------------
try_mutation("lGuard_runs_big: 18 <= L -> 19 <= L", "must",
             ram52=mut_decl(RAM52, "lGuard_runs_big", "(h18 : 18 ≤ L)", "(h18 : 19 ≤ L)"))
try_mutation("lGuard_runs_big: 400000 -> 399999", "must",
             ram52=mut_decl(RAM52, "lGuard_runs_big",
                            "K ≤ 400000 * (n * L + 1)", "K ≤ 399999 * (n * L + 1)"))
try_mutation("e43_runsW52: L <= 17 -> L <= 16 in h2", "must",
             ram52=mut_decl(RAM52, "e43_runsW52",
                            "(h2 : L ≤ 17 → memVal st 2 = 2 * 56 ^ (L - 1))",
                            "(h2 : L ≤ 16 → memVal st 2 = 2 * 56 ^ (L - 1))"))
try_mutation("e43_runsW52: 800008 -> 800007", "must",
             ram52=mut_decl(RAM52, "e43_runsW52",
                            "K ≤ 800008 * (n * L + 1)", "K ≤ 800007 * (n * L + 1)"))
try_mutation("e43_global_runsW52: 803542 -> 803541", "must",
             ram52=mut_decl(RAM52, "e43_global_runsW52",
                            "K ≤ 803542 * (n * L + 1)", "K ≤ 803541 * (n * L + 1)"))
try_mutation("e43_global_runsW52_of_setup: 18 <= L -> 17 <= L", "must",
             ram52=mut_decl(RAM52, "e43_global_runsW52_of_setup",
                            "(h18 : 18 ≤ L)", "(h18 : 17 ≤ L)"))
try_mutation("e43_global_runsW_all: 803843 -> 803842", "must",
             ram52=mut_decl(RAM52, "e43_global_runsW_all",
                            "K ≤ 803843 * (n * L + 1)", "K ≤ 803842 * (n * L + 1)"))
try_mutation("b2Code_runs_any: 1 <= L -> 0 <= L", "must",
             ram52=mut_decl(RAM52, "b2Code_runs_any", "(hL1 : 1 ≤ L)", "(hL1 : 0 ≤ L)"))
try_mutation("b2Code_runs_any: register 0 preserved as register 1", "must",
             ram52=mut_decl(RAM52, "b2Code_runs_any",
                            "regVal t 0 = regVal s 0", "regVal t 0 = regVal s 1"))
try_mutation("b2Code_runs_any: 6 L + 11 -> 6 L + 10", "must",
             ram52=mut_decl(RAM52, "b2Code_runs_any", "6 * L + 11", "6 * L + 10"))
try_mutation("supIn_at: cell 2 -> cell 1", "must",
             ram52=mut_decl(RAM52, "supIn_at",
                            "(h2 : memVal st 2 = B2)", "(h2 : memVal st 1 = B2)"))
try_mutation("bigCode_runsW52: bigCodeW n L -> bigCodeW n (L + 1)", "must",
             ram52=mut_decl(RAM52, "bigCode_runsW52",
                            "Runs (bigCodeW n L) st t K", "Runs (bigCodeW n (L + 1)) st t K"))
try_mutation("b2One: rOne -> rKB", "must",
             ram52=mut_decl(RAM52, "b2One",
                            "AssemblyP1.Noisy5BLGuardRAM41.rOne",
                            "AssemblyP1.Noisy5BLGuardRAM41.rKB", kind="abbrev"))

# --- registration mutations (must be rejected) ----------------------------
try_mutation("registration: #print axioms -> #check", "must",
             main=mut_text(MAIN,
                           "#print axioms AssemblyP1.Noisy5BLGuardRAM52.e43_global_runsW_all",
                           "#check AssemblyP1.Noisy5BLGuardRAM52.e43_global_runsW_all"))
try_mutation("registration: last line duplicated", "must",
             main=MAIN + "\n#print axioms AssemblyP1.Noisy5BLGuardRAM52.e43_global_runsW_all\n")

# --- gap-map mutations (must be rejected) ---------------------------------
try_mutation("gap map: STATUS names RAM51", "must",
             gap=mut_text(GAP, "e43_global_runsW52 runs the whole pipeline",
                          "e43_global_runsW51 runs the whole pipeline"))

# --- note prose probes (survivors reported, not failures) -----------------
try_mutation("note: b2Code time 6 L + 11 -> 6 L + 12", "probe",
             note=mut_text(NOTE, "runs in `6 L + 11` steps", "runs in `6 L + 12` steps"))
try_mutation("note: cost sum 803542 -> 803541", "probe",
             note=mut_text(NOTE, "1 + 3533 + 800008 = 803542", "1 + 3533 + 800008 = 803541"))
try_mutation("note: gate witness L = 136 -> L = 135", "probe",
             note=mut_text(NOTE, "fails at `L = 136` at the gate-minimal",
                           "fails at `L = 135` at the gate-minimal"))
try_mutation("note: 18 <= L -> 17 <= L in the opening status", "probe",
             note=mut_text(NOTE, "`C = 803843`, `18 <= L`), and `e43_global_runsW_all`",
                           "`C = 803843`, `17 <= L`), and `e43_global_runsW_all`"))
try_mutation("note: 18 <= L -> 17 <= L in the ledger", "probe",
             note=mut_text(NOTE, "`18 <= L`) and `e43_global_runsW_all` (`C = 803843`, every",
                           "`17 <= L`) and `e43_global_runsW_all` (`C = 803843`, every"))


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
        print("FAIL: statement-level or registration mutation survived")
        return 1
    print(f"     ({len(must)} statement/registration/gap-map mutations all rejected; "
          f"{len(probes)} note prose probes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
