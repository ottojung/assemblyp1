#!/usr/bin/env python3
"""Finite structural and statement-level checks for q57 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardGateFromSample`` is pinned by the
    SHA-256 of its normalised statement (binders and type up to the proof),
    with a completeness check that rejects a new unpinned declaration of any
    form and a duplicate-name check;
  * the exact normalised statement of each of the eight registered endpoints:
    ``ceilLog2_lt_two_log`` (``ceilLog2 L < 2 ln L + 1``), ``gate_arg_le``
    (``u + ceilLog2 L + 3 <= 8 (u + ln L)``), ``gate_of_sample_bound`` /
    ``gate_of_sample_bound_53`` (``2^c 10^-8 L (u + ln L) <= n`` implies the
    gate for ``c = 200`` / ``c = 53``), ``gate_of_feasible_sample``
    (``Feasible5 L L N (2^-u)`` and ``2^200 N <= n`` imply the gate),
    ``gate_of_nstar5`` (the same at ``Nstar5``),
    ``gateFacts_of_feasible_sample`` (the same hypotheses imply
    ``GateFacts n L u``) and ``gate_not_implied_by_lower_alone`` (the exact
    obstruction witness);
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque``;
  * the exact ordered registration list of the ``GateFromSample`` lines in
    ``AssemblyP1.lean`` (comments stripped) and the module import;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note, the
    ``AUDIT``/``AUDIT-STATUS`` pair quotes the q57 review's verdict and
    the label is still ``OPEN``;
  * the note still says E43 stays OPEN, still records the exact constants
    (``8 (u + ln L)``, ``2^53``, ``2^52``, ``2^147``, ``2^148``, ``8 10^7``,
    ``10^-8``) and still records the obstruction;
  * the line-by-line audit of Section 4: the proof bodies of
    ``Noisy5BLGuardRAM50.e43_global_runsW1`` and
    ``Noisy5BLGuardRAM52.e43_global_runsW52`` are identical after removing
    exactly the five documented blocks, and the preprocessing cost
    expression is literally the same in both;
  * a finite computation (exact integers, not a proof):
    ``8 10^15 <= 2^53``, ``2^52 < 8 10^15``,
    ``2^147 * 8 10^15 <= 2^200 < 2^148 * 8 10^15``, and the obstruction
    witness ``10^-8 * 2 * 7 <= 1`` with ``10^7 * 2 * 10 > 1``;
  * a mutation suite (statement, constant, registration, gap-map, note and
    audit mutations) is rejected.

The printed check count covers the accepted verification only; checks
performed before a mutant is rejected are not counted.

It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import hashlib
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
GATE = ROOT / "AssemblyP1" / "Noisy5BLGuardGateFromSample.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q57-506.md"
RAM50 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM50.lean"
RAM52 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM52.lean"

CHECKS = 0
MUTATIONS = 0


class Fail(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------------------
# source handling
# ---------------------------------------------------------------------------

def strip_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def norm(s: str) -> str:
    return " ".join(s.split())


NAME_END = r"(?![A-Za-z0-9_'])"  # a name may end in an apostrophe: no \b


def signature(src: str, name: str, kind: str = "theorem") -> str:
    """The normalised binders-and-type part of a declaration."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + NAME_END, src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    depth = 0
    i = 0
    while i < len(rest) - 1:
        ch = rest[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and rest.startswith(":=", i):
            break
        i += 1
    return norm(rest[:i])


NEXT = re.compile(
    r"^(?:@\[|(?:private |protected |noncomputable |partial |unsafe |"
    r"scoped |local )*(?:theorem|lemma|def|abbrev|structure|inductive|"
    r"class|instance|example|macro|syntax|notation|elab|macro_rules|"
    r"attribute|mutual|set_option|open|namespace|section|end)\b)", re.M)


def full_decl(src: str, name: str, kind: str) -> str:
    """The normalised whole declaration of a definition or structure."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + NAME_END, src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    nxt = NEXT.search(rest)
    if nxt:
        rest = rest[:nxt.start()]
    return norm(rest)


def decl_text(src: str, kind: str, name: str) -> str:
    if kind in ("theorem", "lemma"):
        return signature(src, name, kind)
    return full_decl(src, name, kind)


DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example"
    r"|macro|syntax|notation|elab|macro_rules|attribute|mutual)\b"
    r"(?:\s+([A-Za-z0-9_'.]+))?", re.M)

DECLKW = re.compile(
    r"\b(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|example"
    r"|macro_rules|macro|syntax|notation|elab|mutual)\b")


def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

# name -> (kind, SHA-256 of the normalised statement) for every declaration
# of Noisy5BLGuardGateFromSample.
WHOLE_53 = {
    "ceilLog2_lt_two_log": ("theorem", "efcb360382fc65f46a8d9ce51f1752f987fae78e18ac8838ba216c94e09a093b"),
    "gate_arg_le": ("theorem", "b46e26d9da612331b006fa0751cbac568006364c1791335042f136c783353bd8"),
    "eight_e15_le_two_pow": ("theorem", "9c2ef79289155431bdb68c4619b75d523e5cf5650c5995ed0f26304c808e1f1d"),
    "eight_e7_le": ("theorem", "1f0554405611c083a6f0da672d942a1f5a20ccaeabda15265d290c1d838d12b1"),
    "shift_fiftyTwo_not_enough": ("theorem", "a09f55be58b6b414e71595a104c29e314ccfb5fb4992331e2881cb5e82be1ac4"),
    "gate_of_sample_bound_shift": ("theorem", "fa513692d884c0b65135ea4102e7b2cdab6d54b83e0d992d7cb20a8688eb0bb2"),
    "gate_of_sample_bound": ("theorem", "55e725616a11ca2a8766898671763548f6dad525840593e114a08a5b339bccb1"),
    "gate_of_sample_bound_53": ("theorem", "d4cd7ae79ede5d7bb89ffe53395cb3f7cd944fd3143c03a0ce7fb768b8f2988d"),
    "gate_of_feasible_sample": ("theorem", "2db9591eb5bb155a2adea89fe7a5d995112f9ad6c4fe7730a514f8b401e9baf6"),
    "gate_of_nstar5": ("theorem", "f3227e0ea9652ee32f53a173a1c6b0a95d02bc8663f7e2530917f8358355035c"),
    "gateFacts_of_feasible_sample": ("theorem", "f75de1a21a4f509d775d850ec419be1e01cd71a18496cf88124faf7609b6a876"),
    "gate_not_implied_by_lower_alone": ("theorem", "6e6b816ec60be34eab53f3c63e8059334a2ed956aa0708aa3661c3d95b6d4137"),
}

# The exact normalised statements of the registered endpoints.
EXPECT_SIG = {
    "ceilLog2_lt_two_log":
        '(L : ℕ) (hL : 2 ≤ L) : (ceilLog2 L : ℝ) < 2 * Real.log (L : ℝ) + 1',
    "gate_arg_le":
        '(L u : ℕ) (hL : 2 ≤ L) (hu : 3 ≤ u) : (u : ℝ) + (ceilLog2 L : ℝ) + 3 ≤ 8 * ((u : ℝ) + Real.log (L : ℝ))',
    "gate_of_sample_bound":
        '{n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (h : 2 ^ 200 * ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log (L : ℝ))) ≤ (n : ℝ)) : gate L u n = true',
    "gate_of_sample_bound_53":
        '{n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (h : 2 ^ 53 * ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log (L : ℝ))) ≤ (n : ℝ)) : gate L u n = true',
    "gate_of_feasible_sample":
        '{N n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u)) (hn : 2 ^ 200 * N ≤ n) : gate L u n = true',
    "gate_of_nstar5":
        '{n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (hex : ∃ N, AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u)) (hn : 2 ^ 200 * AssemblyP1.Noisy5AdjacentLower.Nstar5 L L ((1 / 2 : ℝ) ^ u) hex ≤ n) : gate L u n = true',
    "gateFacts_of_feasible_sample":
        '{N n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u)) (hn : 2 ^ 200 * N ≤ n) : AssemblyP1.Noisy5BLGuardCost.GateFacts n L u',
    "gate_not_implied_by_lower_alone":
        ': ∃ L u n : ℕ, 2 ≤ L ∧ 3 ≤ u ∧ (1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log L) ≤ (n : ℝ) ∧ gate L u n = false',
}

REG_53 = [
    "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.ceilLog2_lt_two_log",
    "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gate_arg_le",
    "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_sample_bound",
    "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_sample_bound_53",
    "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_feasible_sample",
    "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_nstar5",
    "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gateFacts_of_feasible_sample",
    "#print axioms AssemblyP1.Noisy5BLGuardGateFromSample.gate_not_implied_by_lower_alone",
]

# The review cited by the E43 AUDIT line.
REVIEW = "[lean-506-guard-q57-review-506.md](lean-506-guard-q57-review-506.md) §Overall"

REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q57-1..4, E43 stays OPEN**")

NOTE_CITATION = "[lean-506-guard-q57-506.md](lean-506-guard-q57-506.md) §3. E43"

# Prose facts that occur more than once: a presence pin cannot catch a
# mutation of a single occurrence, so the exact multiplicity is pinned too.
NOTE_COUNTS = {
    "kernel-checked two-defect lower bound": 3,
    "feasible5_NstarLB_le": 6,
    "`aaa2d3ed` in `2dd1157f`": 2,
    "`295d2249` at the packet commit": 2,
    "the margin at `2^200` is": 1,
}

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]

COST_EXPR = "32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217"


# ---------------------------------------------------------------------------
# finite computations (evidence, not a proof)
# ---------------------------------------------------------------------------

def ceil_log2(L: int) -> int:
    k = 0
    while (1 << k) < L:
        k += 1
    return k


def constants_exact() -> bool:
    return (8 * 10 ** 15 <= 2 ** 53
            and 2 ** 52 < 8 * 10 ** 15
            and 2 ** 147 * 8 * 10 ** 15 <= 2 ** 200 < 2 ** 148 * 8 * 10 ** 15)


def obstruction_witness() -> bool:
    # L = 2, u = 6, n = 1: 10^-8 * 2 * (6 + ln 2) < 10^-8 * 14 <= 1,
    # while the gate needs 10^7 * 2 * (6 + ceil_log2 2 + 3) = 2 * 10^8.
    return (2 * 7 <= 10 ** 8
            and ceil_log2(2) == 1
            and 10 ** 7 * 2 * (6 + ceil_log2(2) + 3) > 1)


def conversion_grid() -> bool:
    # finite evidence for u + ceilLog2 L + 3 <= 8 (u + ln L): with
    # ln L >= (ceilLog2 L - 1)/2 (the module's proof), the exact integer
    # inequality 4 <= 7u + 3(k-1) must hold for every sampled (L, u).
    for L in range(2, 2000):
        k = ceil_log2(L)
        for u in range(3, 12):
            if not (u + k + 3 <= 8 * u + 4 * (k - 1)):
                return False
    return True


# ---------------------------------------------------------------------------
# the line-by-line audit (Section 4 of the note)
# ---------------------------------------------------------------------------

def proof_body(src: str, name: str) -> str:
    s = strip_comments(src)
    m = re.search(r"^theorem\s+" + re.escape(name) + NAME_END, s, re.M)
    if not m:
        raise Fail(f"theorem {name} not found")
    rest = s[m.end():]
    nxt = NEXT.search(rest)
    if nxt:
        rest = rest[:nxt.start()]
    return rest


def cut(text: str, start: str, end: str) -> str:
    i = text.find(start)
    j = text.find(end)
    if not (0 <= i < j):
        raise Fail(f"audit anchor not found: {start!r} .. {end!r}")
    return text[:i] + text[j:]


def audit_equal(ram50: str, ram52: str) -> bool:
    a = proof_body(ram50, "e43_global_runsW1")
    b = proof_body(ram52, "e43_global_runsW52")
    # the documented header difference
    if "hfit" not in a.split(":= by")[0] or "h18" not in b.split(":= by")[0]:
        return False
    # the documented b2Code difference
    if "b2Code_runs_any" not in b or "hB2cell" not in a:
        return False
    # the two blocks that only the q51 proof has
    if "hB2'" not in a or "hSup4" not in a:
        return False
    if "hB2'" in b or "hSup4" in b:
        return False
    # the final call difference
    if "e43_after_pre_runs" not in a or "e43_runsW52" not in b:
        return False
    a = a[a.find(":= by"):]
    b = b[b.find(":= by"):]
    a = cut(a, "obtain ⟨s1", "have h1 :")
    b = cut(b, "obtain ⟨s1", "have h1 :")
    a = cut(a, "have hB2'", "have hCompFrame")
    a = cut(a, "have hSup4", "rw [hK4] at hPc")
    a = cut(a, "obtain ⟨t, Kg", "have hu : u ≤ n := hF.huN")
    b = cut(b, "obtain ⟨t, Kg", "have hu : u ≤ n := hF.huN")
    return norm(a) == norm(b)


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(gate_src: str, main: str, gap: str, note: str,
           ram50: str, ram52: str) -> None:
    g = strip_comments(gate_src)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(g)]
    check(len(found) == len(set(found)), "duplicate declaration name in the gate module")
    check(set(found) == set(WHOLE_53), "not every declaration of the gate module is pinned")
    kinds = {name: kind for kind, name in DECL.findall(g) if name}
    for name, (kind, h) in WHOLE_53.items():
        check(kinds[name] == kind, f"the kind of {name} changed")
        check(sha(decl_text(g, kind, name)) == h, f"the statement of {name} changed")
    # Completeness: DECL only sees a declaration that starts a line, so a
    # declaration appended to the end of an existing line would otherwise
    # escape the pin set.
    for m in DECLKW.finditer(g):
        line_start = g.rfind("\n", 0, m.start()) + 1
        d = DECL.match(g, line_start)
        check(d is not None and d.start() <= m.start() < d.end(),
              f"declaration keyword {m.group(0)!r} is not in a pinned declaration")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", g), f"forbidden {tok} in the gate module")

    for name, expected in EXPECT_SIG.items():
        check(signature(g, name) == expected, f"the statement of {name} changed")

    # registration (comments stripped: a commented-out line does not count)
    reg = [norm(ln) for ln in strip_comments(main).splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardGateFromSample\b", ln)]
    check(reg == REG_53, "the gate-module registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardGateFromSample"
              for ln in main.splitlines()),
          "the gate module is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(mnote is not None and norm(mnote.group(1)) == NOTE_CITATION,
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN")
    maudit = re.search(r"^AUDIT: (.*)$", block43, re.M)
    check(maudit is not None and norm(maudit.group(1)) == REVIEW,
          "the E43 AUDIT does not cite the q57 review")
    mast = re.search(r"^AUDIT-STATUS: <<(.*)>>$", block43, re.M)
    check(mast is not None and norm(mast.group(1)) == norm(REVIEW_VERDICT),
          "the E43 AUDIT-STATUS is not the q57 review verdict")
    check(re.search(r"^## 3\. E43$", note, re.M) is not None,
          "the note has no section 3 'E43' for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check("Noisy5BLGuardGateFromSample" in mstat.group(1),
          "the E43 STATUS does not mention this packet's module")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")

    # the note still records what is proved and what is not
    noted = norm(note)
    mstatus_par = re.search(r"^Status:.*?(?=\n\s*\n)", note, re.M | re.S)
    check(mstatus_par is not None, "the note has no opening Status paragraph")
    check("E43 stays OPEN" in norm(mstatus_par.group(0)),
          "the note's opening status no longer says E43 stays OPEN")
    for marker in [
        "E43 stays OPEN",
        "10^-8 L (u + ln L) <= N",
        "u + ceilLog2 L + 3 <= 8 (u + ln L)",
        "2^53",
        "2^52",
        "2^147",
        "2^148",
        "`2^147 * 8 10^15 <= 2^200 < 2^148 * 8 10^15`",
        "8 10^7",
        "10^-8",
        "gate_not_implied_by_lower_alone",
        "The lower bound alone does not imply the gate",
        "No discrepancy was found, so nothing was repaired.",
        "`GateFacts n L u` and `gate L u n = true` are no longer prepared: they are derived",
        "kernel-checked two-defect lower bound",
        "Build completed successfully (9373 jobs)",
        "Noisy5LowerBoundAssembly.feasible5_NstarLB_le",
        "`feasible5_mono` reduces",
        "`aaa2d3ed` in `2dd1157f`",
    ]:
        check(marker in noted, "the note no longer records: " + marker)
    for phrase, k in NOTE_COUNTS.items():
        check(noted.count(phrase) == k,
              "the note's occurrence count of %r changed" % phrase)

    # the audit of Section 4
    check(COST_EXPR in ram50 and COST_EXPR in ram52,
          "the preprocessing cost expression is not literally the same in both proofs")
    check(audit_equal(ram50, ram52),
          "the q56 preprocessing proof differs from the q51 one outside the five documented blocks")

    # finite computation (evidence, not a proof)
    check(constants_exact(), "the exact constants do not reproduce the margin")
    check(obstruction_witness(), "the obstruction witness does not reproduce")
    check(conversion_grid(), "the gate conversion fails on the sampled grid")


def run_mutations(gate_src: str, main: str, gap: str, note: str,
                  ram50: str, ram52: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(newgate, newmain, newgap, newnote, label,
                    new50=ram50, new52=ram52):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(newgate, newmain, newgap, newnote, new50, new52)
        except Fail:
            MUTATIONS += 1
            CHECKS = saved
            return
        CHECKS = saved
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, src):
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src, count=1)

    def rsub(old, new, src):
        """Replace the last occurrence (the proof body, not the statement)."""
        i = src.rfind(old)
        if i < 0:
            raise Fail("mutation source not found: " + old)
        return src[:i] + new + src[i + len(old):]

    # statement-level Lean mutations
    expect_fail(sub("8 * ((u : ℝ) + Real.log (L : ℝ))",
                    "7 * ((u : ℝ) + Real.log (L : ℝ))", gate_src),
                main, gap, note, "conversion constant changed")
    expect_fail(sub("2 ^ 200 * ((1 / 100000000 : ℝ)",
                    "2 ^ 199 * ((1 / 100000000 : ℝ)", gate_src),
                main, gap, note, "sample-size shift changed")
    expect_fail(sub("2 ^ 53 * ((1 / 100000000 : ℝ)",
                    "2 ^ 54 * ((1 / 100000000 : ℝ)", gate_src),
                main, gap, note, "least shift changed")
    expect_fail(sub("(hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u))",
                    "(hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 4 : ℝ) ^ u))",
                    gate_src),
                main, gap, note, "error exponent changed")
    expect_fail(sub("(hn : 2 ^ 200 * N ≤ n) : gate L u n = true",
                    "(hn : 2 ^ 200 * N ≤ n) : gate L u n = false", gate_src),
                main, gap, note, "gate conclusion changed")
    expect_fail(sub("(hn : 2 ^ 200 * N ≤ n) : AssemblyP1.Noisy5BLGuardCost.GateFacts n L u",
                    "(hn : 2 ^ 200 * N ≤ n) : 35 ≤ AssemblyP1.Noisy5BLGuardCost.W n L",
                    gate_src),
                main, gap, note, "GateFacts conclusion narrowed")
    expect_fail(sub("(hL : 2 ≤ L) (hu : 3 ≤ u)\n    (hN",
                    "(hL : 2 ≤ L) (hu : 2 ≤ u)\n    (hN", gate_src),
                main, gap, note, "exponent hypothesis weakened")
    expect_fail(gate_src.replace("end AssemblyP1.Noisy5BLGuardGateFromSample",
                                 "theorem extra : True := trivial\n\nend AssemblyP1.Noisy5BLGuardGateFromSample"),
                main, gap, note, "new unpinned declaration")
    expect_fail(gate_src.replace("end AssemblyP1.Noisy5BLGuardGateFromSample",
                                 "end AssemblyP1.Noisy5BLGuardGateFromSample theorem extra : True := trivial"),
                main, gap, note, "declaration appended to the end line")

    # registration mutations
    expect_fail(gate_src, sub(REG_53[0] + "\n" + REG_53[1], REG_53[1] + "\n" + REG_53[0], main),
                gap, note, "registration order changed")
    expect_fail(gate_src, sub(REG_53[7] + "\n", "", main),
                gap, note, "registration removed")
    expect_fail(gate_src, sub("import AssemblyP1.Noisy5BLGuardGateFromSample",
                              "import AssemblyP1.Noisy5BLGuardRAM52", main),
                gap, note, "module import removed")

    # gap-map mutations (applied to the E43 entry only)
    def in_e43(fn, src):
        blocks = list(re.finditer(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", src, re.M | re.S))
        if len(blocks) != 1:
            raise Fail("the E43 entry is not unique")
        b = blocks[0]
        return src[:b.start()] + fn(b.group(0)) + src[b.end():]

    expect_fail(gate_src, main,
                in_e43(lambda b: b.replace("LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), gap),
                note, "E43 label changed")
    expect_fail(gate_src, main,
                in_e43(lambda b: b.replace("NOTE: " + NOTE_CITATION,
                                           "NOTE: " + NOTE_CITATION + "\nNOTE: duplicate", 1), gap),
                note, "duplicate NOTE line")
    expect_fail(gate_src, main,
                in_e43(lambda b: b.replace("STATUS: <<", "STATUS: <<mutated ", 1), gap),
                note, "E43 STATUS changed")
    expect_fail(gate_src, main,
                in_e43(lambda b: b.replace("NOTE: " + NOTE_CITATION,
                                           "NOTE: [lean-506-guard-q56-506.md](lean-506-guard-q56-506.md) §3. E43", 1), gap),
                note, "E43 NOTE re-pointed")
    expect_fail(gate_src, main,
                in_e43(lambda b: b.replace("AUDIT: " + REVIEW,
                                           "AUDIT: [lean-506-guard-q55-review-506.md](lean-506-guard-q55-review-506.md) §Overall", 1), gap),
                note, "E43 AUDIT re-pointed")
    expect_fail(gate_src, main,
                in_e43(lambda b: b.replace("E43 stays OPEN**>>", "E43 is proved**>>", 1), gap),
                note, "E43 AUDIT-STATUS weakened")
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M).group(1)

    def nsub(old, new, src):
        """Whitespace-tolerant replacement of every occurrence."""
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src)

    expect_fail(gate_src, main, gap,
                nsub(note_status, nsub("E43 stays OPEN", "E43 is proved", note_status), note),
                "note STATUS changed")
    expect_fail(gate_src, main, gap,
                nsub("E43 stays OPEN", "E43 is proved", note),
                "note opening status changed")
    expect_fail(gate_src, main, gap,
                note.replace("2^53", "2^54"), "note constant changed")
    expect_fail(gate_src, main, gap,
                note.replace("`2^147 * 8 10^15 <= 2^200 < 2^148 * 8 10^15`",
                             "`2^147 * 8 10^15 <= 2^200`"),
                "note margin changed")
    expect_fail(gate_src, main, gap,
                nsub("The lower bound alone does not imply the gate",
                     "The lower bound implies the gate", note),
                "note claims the gate from the lower bound")
    expect_fail(gate_src, main, gap,
                nsub("No discrepancy was found, so nothing was repaired.",
                     "A discrepancy was found and repaired.", note),
                "note audit claim changed")
    expect_fail(gate_src, main, gap,
                note.replace("## 3. E43", "## 3. Runtime", 1),
                "note E43 section renamed")
    expect_fail(gate_src, main, gap,
                note.replace("## Ledger", "## Summary", 1),
                "note Ledger removed")

    # audit mutations: a numeral of the shared preprocessing proof changed
    expect_fail(gate_src, main, gap, note,
                "audit cost constant changed", new52=rsub("803542", "803541", ram52))
    expect_fail(gate_src, main, gap, note,
                "audit pre bound changed", new52=rsub("3533", "3532", ram52))
    expect_fail(gate_src, main, gap, note,
                "audit guard bound changed", new52=rsub("800008", "800007", ram52))
    expect_fail(gate_src, main, gap, note,
                "audit cost expression changed", new52=rsub("272 * n", "271 * n", ram52))


def main() -> None:
    gate_src = GATE.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    ram50 = RAM50.read_text()
    ram52 = RAM52.read_text()
    verify(gate_src, main_src, gap, note, ram50, ram52)
    accepted = CHECKS
    run_mutations(gate_src, main_src, gap, note, ram50, ram52)
    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    main()
