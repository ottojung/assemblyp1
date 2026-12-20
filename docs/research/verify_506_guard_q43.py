#!/usr/bin/env python3
"""Finite structural and statement-level checks for q43 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact whole-statement declarations (binders and type, so an added
    or removed hypothesis is caught) of every theorem of
    ``Noisy5BLGuardRAM37``, the exact body of ``PassFrame`` and the exact
    fields of ``DataDisj``, with a completeness check that rejects any new
    unpinned declaration (theorem, lemma, definition, abbreviation,
    structure, inductive, class, instance or example, macro, syntax,
    notation, elaboration rule, attribute or mutual block, whatever its
    modifiers, attributes or indentation);
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``30 * L + 43`` for the pass, ``1 + (30 * L + 43) + K`` for the E43
    composition) and the exact bounds (``K <= 800008 (nL + 1)`` for the
    guard, ``K <= 800045 (nL + 1)`` for the explicit total), plus the
    ``psiOK`` output tail;
  * that ``preCodeW_guard_runs`` concludes both ``GuardIn20W`` and ``SupIn``
    at the final state, and that ``guardIn20W_frame`` concludes the bundle
    at ``t``;
  * that the module never mentions the fixed ``SB`` (only ``SBw``);
  * the exact ordered registration list of the ``RAM37`` lines in
    ``AssemblyP1.lean``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note and the label is
    still ``OPEN``;
  * a mutation suite (statement, definition, structure, frame, register,
    registration, gap-map and note mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM37 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM37.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q43-506.md"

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


def signature(src: str, name: str, kind: str = "theorem") -> str:
    """The normalised binders-and-type part of a declaration, without proof."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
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


def block(src: str, name: str, kind: str = "def") -> str:
    """The normalised full text of a declaration up to the next top-level line."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    lines = rest.splitlines()
    out = [lines[0]]
    for ln in lines[1:]:
        if ln.strip() and not ln[0].isspace():
            break
        out.append(ln)
    return norm("\n".join(out))


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

DEFS = {
    "PassFrame":
        "{n L : ℕ} (s t : State (width n L)) (gBase cb : ℕ) : Prop :="
        " ∀ x : ℕ, x < 2 ^ width n L → ¬(gBase ≤ x ∧ x < gBase + L) →"
        " ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x",
}

STRUCTS = {
    "DataDisj":
        "(n L u cb gBase qbase rb gb : ℕ) : Prop where"
        " hCb5 : 5 ≤ cb hCbNL : cb ≤ n * L hQBaseNL : n * L + 4 ≤ qbase"
        " hGBaseGb : gBase + L ≤ gb hGBaseRb : gBase + L ≤ rb"
        " hAccGBase : n * L + 12 ≤ gBase"
        " hQBaseGBase : qbase + 9 * GQ u ≤ gBase"
        " hScratchGBase : gBase + L ≤ SBw n L",
}

WHOLE = {
    "preserves_block_append":
        "{r : Reg} {is js : List Instr} (h1 : preserves r (block is))"
        " (h2 : preserves r (block js)) : preserves r (block (is ++ js))",
    "preserves_preSetupW_zero":
        "(n L : ℕ) : preserves 0 (block (preSetupW n L))",
    "preserves_preSetupW_one":
        "(n L : ℕ) : preserves 1 (block (preSetupW n L))",
    "preserves_innerCode_zero":
        ": preserves 0 innerCode",
    "preserves_innerCode_one":
        ": preserves 1 innerCode",
    "preserves_preCodeW_zero":
        "(n L : ℕ) : preserves 0 (preCodeW n L)",
    "preserves_preCodeW_one":
        "(n L : ℕ) : preserves 1 (preCodeW n L)",
    "regVal_zero_one_of_runs":
        "{n L : ℕ} {st t : State (width n L)} {K : ℕ}"
        " (h : Runs (preCodeW n L) st t K) :"
        " regVal t 0 = regVal st 0 ∧ regVal t 1 = regVal st 1",
    "mem_eq_of_memVal_eq":
        "{w : ℕ} {s t : State w} {x : ℕ} (h : memVal t x = memVal s x) :"
        " t.mem (encode w x) = s.mem (encode w x)",
    "frame_below_cb":
        "{n L : ℕ} {s t : State (width n L)} {gBase cb x : ℕ}"
        " (hframe : PassFrame s t gBase cb) (hCbGBase : cb + 4 ≤ gBase)"
        " (hGBaseW : gBase < 2 ^ width n L) (hx : x < cb) :"
        " memVal t x = memVal s x",
    "frame_above_SBw":
        "{n L : ℕ} {s t : State (width n L)} {gBase cb x : ℕ}"
        " (hframe : PassFrame s t gBase cb) (hCbGBase : cb + 4 ≤ gBase)"
        " (hGBaseSB : gBase + L ≤ SBw n L) (hx : SBw n L ≤ x)"
        " (hxW : x < 2 ^ width n L) : memVal t x = memVal s x",
    "frame_scratch":
        "{n L : ℕ} {s t : State (width n L)} {gBase cb k : ℕ}"
        " (hframe : PassFrame s t gBase cb) (hCbGBase : cb + 4 ≤ gBase)"
        " (hGBaseSB : gBase + L ≤ SBw n L) (hk : k < 32) :"
        " memVal t (SBw n L + k) = memVal s (SBw n L + k)",
    "readsFlat_frame":
        "{w L n : ℕ} {s t : State w} {rb gBase cb : ℕ}"
        " {rr : Fin n → DNARead L}"
        " (hframe : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + L) →"
        " ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x)"
        " (hRb : gBase + L ≤ rb) (hCbRb : cb + 4 ≤ rb)"
        " (hRbW : rb + n * L ≤ 2 ^ w) (h : ReadsFlat s rb rr) :"
        " ReadsFlat t rb rr",
    "genomeFlat_frame":
        "{w L : ℕ} {s t : State w} {gb gBase cb : ℕ} {g : DNARead L}"
        " (hframe : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + L) →"
        " ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x)"
        " (hGb : gBase + L ≤ gb) (hCbGb : cb + 4 ≤ gb)"
        " (hGbW : gb + L ≤ 2 ^ w) (h : GenomeFlat s gb g) :"
        " GenomeFlat t gb g",
    "accMem_frame":
        "{w L : ℕ} {s t : State w} {sumBase sqBase gBase cb : ℕ}"
        " {sums sqs : DNA → ℕ}"
        " (hframe : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + L) →"
        " ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x)"
        " (hSumGBase : sumBase + 4 ≤ gBase) (hSqGBase : sqBase + 4 ≤ gBase)"
        " (hCbSum : cb + 4 ≤ sumBase) (hCbSq : cb + 4 ≤ sqBase)"
        " (hSumW : sumBase + 4 ≤ 2 ^ w) (hSqW : sqBase + 4 ≤ 2 ^ w)"
        " (h : AccMem s sumBase sqBase sums sqs) :"
        " AccMem t sumBase sqBase sums sqs",
    "qTabMem_frame":
        "{w n L u : ℕ} {s t : State w} {qbase gBase cb : ℕ}"
        " {rr : Fin n → DNARead L}"
        " (hframe : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + L) →"
        " ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x)"
        " (hQBaseGBase : qbase + 9 * GQ u ≤ gBase)"
        " (hCbQBase : cb + 4 ≤ qbase) (hQw : qbase + 9 * GQ u < 2 ^ w)"
        " (h : QTabMem s qbase n L u rr) : QTabMem t qbase n L u rr",
    "DataDisj.cbGBase":
        "{n L u cb gBase qbase rb gb : ℕ}"
        " (h : DataDisj n L u cb gBase qbase rb gb) : cb + 4 ≤ gBase",
    "DataDisj.cbGb":
        "{n L u cb gBase qbase rb gb : ℕ}"
        " (h : DataDisj n L u cb gBase qbase rb gb) : cb + 4 ≤ gb",
    "DataDisj.cbRb":
        "{n L u cb gBase qbase rb gb : ℕ}"
        " (h : DataDisj n L u cb gBase qbase rb gb) : cb + 4 ≤ rb",
    "DataDisj.cbQBase":
        "{n L u cb gBase qbase rb gb : ℕ}"
        " (h : DataDisj n L u cb gBase qbase rb gb) : cb + 4 ≤ qbase",
    "h5_lt_width":
        "(n L : ℕ) : (5 : ℕ) < 2 ^ width n L",
    "guardIn20W_frame":
        "{n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}"
        " {rr : Fin n → DNARead L} {st t : State (width n L)}"
        " (h : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)"
        " (hd : DataDisj n L u cb gBase qbase rb gb)"
        " (hframe : PassFrame st t gBase cb) (hGMem : GMem t gBase g)"
        " (hCnt : CntMem t cb (fun a => readCount g a))"
        " (hN : regVal t 0 = regVal st 0) (hL : regVal t 1 = regVal st 1) :"
        " GuardIn20W t L n u B2 rb gb cb gBase qbase bndBase g rr",
    "supIn_frame":
        "{n L u B2 rb gb cb gBase qbase : ℕ} {g : DNARead L}"
        " {rr : Fin n → DNARead L} {st t : State (width n L)}"
        " (h : SupIn st L n u B2 rb gb g rr)"
        " (hd : DataDisj n L u cb gBase qbase rb gb)"
        " (hframe : PassFrame st t gBase cb)"
        " (hRbW : rb + n * L ≤ 2 ^ width n L)"
        " (hGbW : gb + L ≤ 2 ^ width n L)"
        " (hL : regVal t 1 = regVal st 1) : SupIn t L n u B2 rb gb g rr",
    "preCodeW_guard_runs":
        "{n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}"
        " {st : State (width n L)} (hLa : LayoutW n L u) (hL0 : 0 < L)"
        " (hnL : 17 ≤ n * L)"
        " (h : GuardIn20W st L n u B2 (rbW n L u) (gbW n L u) cbW"
        " (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)"
        " (hsup : SupIn st L n u B2 (rbW n L u) (gbW n L u) g rr) :"
        " ∃ t, Runs (preCodeW n L) st t (30 * L + 43) ∧"
        " GuardIn20W t L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)"
        " (qBaseW n L) (bndBaseW n L u) g rr ∧"
        " SupIn t L n u B2 (rbW n L u) (gbW n L u) g rr",
    "e43_total_runsW":
        "{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)"
        " (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L}"
        " {rr : Fin n → DNARead L} {st : State (width n L)}"
        " (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u)"
        " (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)"
        " (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u)"
        " g rr) : ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) st t"
        " (1 + (30 * L + 43) + K) ∧ K ≤ 800008 * (n * L + 1) ∧"
        " regVal t outOK ="
        " (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)",
    "e43_total_boundW":
        "{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)"
        " (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L}"
        " {rr : Fin n → DNARead L} {st : State (width n L)}"
        " (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u)"
        " (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)"
        " (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u)"
        " g rr) : ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) st t K ∧"
        " K ≤ 800045 * (n * L + 1) ∧ regVal t outOK ="
        " (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)",
    "e43_total_runsW_at":
        "{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17)"
        " (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)"
        " (g : DNARead L) (rr : Fin n → DNARead L) :"
        " ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L))"
        " (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW"
        " (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧"
        " K ≤ 800045 * (n * L + 1) ∧ regVal t outOK ="
        " (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)",
}

REG_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.preserves_block_append",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.preserves_preSetupW_zero",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.preserves_preSetupW_one",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.preserves_innerCode_zero",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.preserves_innerCode_one",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.preserves_preCodeW_zero",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.preserves_preCodeW_one",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.regVal_zero_one_of_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.mem_eq_of_memVal_eq",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.frame_below_cb",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.frame_above_SBw",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.frame_scratch",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.readsFlat_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.genomeFlat_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.accMem_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.qTabMem_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.DataDisj.cbGBase",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.DataDisj.cbGb",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.DataDisj.cbRb",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.DataDisj.cbQBase",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.h5_lt_width",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.guardIn20W_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.supIn_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.preCodeW_guard_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.e43_total_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.e43_total_boundW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM37.e43_total_runsW_at",
]

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]

# the fixed scratch base, not its width-dependent namesake SBw
FIXED_SB = re.compile(r"(?<![\w.])SB(?![\w])")

# every top-level declaration form (with attributes, modifiers and leading
# whitespace), so a new declaration cannot hide behind a different keyword
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example"
    r"|macro|syntax|notation|elab|macro_rules|attribute|mutual)\b"
    r"(?:\s+([A-Za-z0-9_'.]+))?", re.M)


# ---------------------------------------------------------------------------
# extraction
# ---------------------------------------------------------------------------

def runs_cost(sig: str, program: str) -> str:
    """The cost expression inside the outer parentheses of a Runs statement."""
    m = re.search(r"Runs \(" + program + r"\) [^ ]+ [^ ]+ \((.*?)\) ∧", sig)
    if not m:
        raise Fail("no Runs cost in " + sig)
    return norm(m.group(1))


def guard_bound(sig: str) -> str:
    m = re.search(r"K ≤ (.*?) ∧", sig)
    if not m:
        raise Fail("no K bound in " + sig)
    return norm(m.group(1))


def output_tail(sig: str) -> str:
    m = re.search(r"regVal t outOK = (.*)$", sig)
    if not m:
        raise Fail("no output tail in " + sig)
    return norm(m.group(1))


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram37: str, main: str, gap: str, note: str) -> None:
    r37 = strip_comments(ram37)

    for name, body in DEFS.items():
        check(block(r37, name) == norm(body), f"definition {name} changed")

    for name, body in STRUCTS.items():
        check(block(r37, name, kind="structure") == norm(body),
              f"structure {name} changed")

    for name, sig in WHOLE.items():
        check(signature(r37, name) == sig, f"declaration {name} changed")

    # the exact costs and bounds parsed out of the statements
    pass_sig = signature(r37, "preCodeW_guard_runs")
    check(runs_cost(pass_sig, "preCodeW n L") == "30 * L + 43",
          "the pass cost changed")
    check("GuardIn20W t" in pass_sig and "SupIn t" in pass_sig,
          "the pass theorem no longer concludes both bundles at t")
    total_sig = signature(r37, "e43_total_runsW")
    check(runs_cost(total_sig, r"\.seq \(preCodeW n L\) \(e43CodeW n L\)")
          == "1 + (30 * L + 43) + K", "the total cost expression changed")
    check(guard_bound(total_sig) == "800008 * (n * L + 1)",
          "the guard bound changed")
    check(output_tail(total_sig) ==
          "(if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)",
          "the total output tail changed")
    bound_sig = signature(r37, "e43_total_boundW")
    check("Runs (.seq (preCodeW n L) (e43CodeW n L)) st t K ∧" in bound_sig,
          "the explicit-bound Runs cost is not K")
    check(guard_bound(bound_sig) == "800045 * (n * L + 1)",
          "the explicit total constant changed")
    check(output_tail(bound_sig) ==
          "(if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)",
          "the explicit-bound output tail changed")
    frame_sig = signature(r37, "guardIn20W_frame")
    check(frame_sig.endswith(
        ": GuardIn20W t L n u B2 rb gb cb gBase qbase bndBase g rr"),
        "the bundle frame no longer concludes GuardIn20W at t")
    check(signature(r37, "supIn_frame").endswith(
        ": SupIn t L n u B2 rb gb g rr"),
        "the SupIn frame no longer concludes SupIn at t")

    # every declaration of the module is pinned above, whatever its keyword,
    # modifiers, attributes or indentation
    found = [name if name else f"<anonymous {kind}>"
             for kind, name in DECL.findall(r37)]
    check(len(found) == len(set(found)), "duplicate declaration name in the module")
    check(set(found) == set(WHOLE) | set(DEFS) | set(STRUCTS),
          "not every declaration of the module is pinned")

    # the module never mentions the fixed SB
    check(not FIXED_SB.search(r37), "the module mentions the fixed SB")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM37\.", ln)]
    check(reg == REG_BLOCK, "the RAM37 registration list changed")
    check("import AssemblyP1.Noisy5BLGuardRAM37" in main,
          "RAM37 is not imported by the library root")

    # no forbidden constructs
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r37), f"forbidden {tok} in RAM37")

    # the gap-map entry and the note
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check("lean-506-guard-q43-506.md" in mnote.group(1) and "§3" in mnote.group(1),
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN (a label was upgraded or changed)")
    check(re.search(r"^## 3\.", note, re.M) is not None,
          "the note has no section 3 for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")


def run_mutations(ram37: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new37, newmain, newgap, newnote, label):
        global MUTATIONS
        try:
            verify(new37, newmain, newgap, newnote)
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, src):
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src, count=1)

    # statement-level mutations
    expect_fail(sub("Runs (preCodeW n L) st t (30 * L + 43)",
                    "Runs (preCodeW n L) st t (30 * L + 42)", ram37),
                main, gap, note, "pass cost changed")
    expect_fail(sub("1 + (30 * L + 43) + K", "1 + (30 * L + 44) + K", ram37),
                main, gap, note, "total cost changed")
    expect_fail(sub("K ≤ 800008 * (n * L + 1)", "K ≤ 800007 * (n * L + 1)", ram37),
                main, gap, note, "guard constant changed")
    expect_fail(sub("K ≤ 800045 * (n * L + 1)", "K ≤ 800044 * (n * L + 1)", ram37),
                main, gap, note, "explicit total constant changed")
    expect_fail(sub("then 1 else 0)", "then 0 else 1)", ram37),
                main, gap, note, "output polarity changed")
    expect_fail(sub(": GuardIn20W t L n u B2 rb gb cb gBase qbase bndBase g rr",
                    ": GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr", ram37),
                main, gap, note, "bundle frame conclusion changed")
    expect_fail(sub("(hL : regVal t 1 = regVal st 1) : SupIn t",
                    "(hL : regVal t 0 = regVal st 0) : SupIn t", ram37),
                main, gap, note, "SupIn frame register changed")
    expect_fail(sub("(n L : ℕ) : preserves 0 (preCodeW n L)",
                    "(n L : ℕ) : preserves 1 (preCodeW n L)", ram37),
                main, gap, note, "register frame changed")
    expect_fail(sub("hCb5 : 5 ≤ cb", "hCb5 : 4 ≤ cb", ram37),
                main, gap, note, "DataDisj lower bound weakened")
    expect_fail(sub("hQBaseGBase : qbase + 9 * GQ u ≤ gBase",
                    "hQBaseGBase : qbase + 8 * GQ u ≤ gBase", ram37),
                main, gap, note, "DataDisj Q bound weakened")
    expect_fail(sub("hAccGBase : n * L + 12 ≤ gBase",
                    "hAccGBase : n * L + 8 ≤ gBase", ram37),
                main, gap, note, "DataDisj accumulator bound weakened")
    expect_fail(sub("(hnL : 17 ≤ n * L)", "(hnL : 16 ≤ n * L)", ram37),
                main, gap, note, "pass hypothesis weakened")
    expect_fail(sub("memVal t x = memVal s x := by",
                    "memVal t x = memVal s x := by", ram37).replace(
                        "memVal t x = memVal s x := by", "memVal s x = memVal t x := by", 1),
                main, gap, note, "frame direction changed")
    # definition mutation: a continuation after a blank line in DataDisj
    expect_fail(sub("hScratchGBase : gBase + L ≤ SBw n L",
                    "hScratchGBase : gBase + L ≤ SBw n L\n\n  hExtra : True", ram37),
                main, gap, note, "structure continued after a blank line")
    expect_fail(ram37 + "\nlemma sneaky : True := trivial\n", main, gap, note,
                "unpinned lemma added")
    expect_fail(ram37 + "\nconstant sneaky : False\n", main, gap, note,
                "unpinned constant added")
    expect_fail(ram37 + "\ninductive Sneaky : Type where | mk : Sneaky\n", main, gap, note,
                "unpinned inductive added")
    expect_fail(ram37 + "\nnotation \"Ψ\" => 1\n", main, gap, note,
                "unpinned notation added")
    # registration mutations
    expect_fail(ram37, main.replace(REG_BLOCK[0] + "\n", "", 1), gap, note,
                "registration removed")
    expect_fail(ram37, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration duplicated")
    expect_fail(ram37, main.replace(REG_BLOCK[0] + "\n" + REG_BLOCK[1],
                                   REG_BLOCK[1] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration reordered")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram37, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram37, main, gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1),
                note, "duplicate STATUS")
    expect_fail(ram37, main, gap.replace(
        "[lean-506-guard-q43-506.md](lean-506-guard-q43-506.md) §3. E43",
        "[lean-506-guard-q42-506.md](lean-506-guard-q42-506.md) §3. E43", 1),
        note, "NOTE cites the wrong note")
    expect_fail(ram37, main, gap.replace(e43, e43.replace(
        "LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), 1), note, "E43 label upgraded")
    expect_fail(ram37, main, gap.replace(e43, re.sub(
        r"^AUDIT: .*\n", "", e43, count=1, flags=re.M), 1), note, "E43 AUDIT removed")
    # note mutation: section 3 renumbered
    expect_fail(ram37, main, gap, note.replace("## 3. E43", "## 5. E43", 1),
                "note section 3 renumbered")
    # note mutation: STATUS edited in the note only
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram37, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")


def main_run() -> int:
    try:
        ram37 = RAM37.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram37, main, gap, note)
        run_mutations(ram37, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
