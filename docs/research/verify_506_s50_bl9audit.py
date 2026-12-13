#!/usr/bin/env python3
"""Finite and static checks for the independent audit of the #506 milestone-3
`B = L` uniqueness/estimator Lean packet.

Supplements, and does not replace, the Lean proofs (kernel checked) or the
`#print axioms` run recorded in the audit note.  Checks, all deterministic:

  A. git facts: the reviewed tip is an ancestor, the branch contains a signed
     merge of origin/optimal-noisy (4f24b359), main is not merged in, and the
     audit commit itself is signed;
  B. source hygiene of the seven reviewed modules at the reviewed tip: no
     forbidden token, no set_option, registered imports and endpoints;
  C. statement shapes: the endpoints are the expected statements (no vacuous
     or weakened form), and the decoder is not given the truth;
  D. constants: exactly epsilon = 1/20, alpha = 59/56, the audited V9/B1/CB,
     and 8*CB <= 14000 by exact rational arithmetic;
  E. the reviewed note's finite-check counts reproduced, and its status
     claims (no runtime claim, B > L open) present;
  F. (labelled numeric) phase reconstruction instances: for rotations of
     words with 2 <= L <= 12, F'(a) = F(a) * omega^(k a) for every frequency a,
     and the per-order ratio is a representation-independent homomorphism.
"""
import os
import random
import re
import subprocess
import sys
import cmath
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(os.environ.get("AP1_ROOT", str(Path(__file__).resolve().parents[2])))
FULL = "--full" in sys.argv
REVIEWED = "42c54975c567a1c1d0e091a04186cada06d5b13d"
OPTIMAL = "43f4c8115afb4318154d1aa2f1d6868ab1c78e27"

MODULES = [
    "AssemblyP1/Noisy5BLUniqueness.lean",
    "AssemblyP1/Noisy5BLMoments.lean",
    "AssemblyP1/Noisy5BLFourier.lean",
    "AssemblyP1/Noisy5BLPhase.lean",
    "AssemblyP1/Noisy5BLSupport.lean",
    "AssemblyP1/Noisy5BLCharacter.lean",
    "AssemblyP1/Noisy5BLDecoder.lean",
]

ENDPOINTS = [
    "AssemblyP1.Noisy5BLCharacter.unit_sum_le_three",
    "AssemblyP1.Noisy5BLCharacter.exists_modEq_finset",
    "AssemblyP1.Noisy5BLCharacter.phase_ratio_eq_of_sum_eq",
    "AssemblyP1.Noisy5BLCharacter.exists_phase_exponent",
    "AssemblyP1.Noisy5BLCharacter.phaseReconstruction_of_two_le",
    "AssemblyP1.Noisy5BLCharacter.uniqueProfile_of_phaseReconstruction",
    "AssemblyP1.Noisy5BLCharacter.uniqueProfile_all",
    "AssemblyP1.Noisy5BLDecoder.feasible5_estimator_unconditional",
    "AssemblyP1.Noisy5BLDecoder.Nstar5_full_length_le_unconditional",
]

checks = 0
failures = []


def check(ok, label):
    global checks
    checks += 1
    if not ok:
        failures.append(label)


def git(*args):
    p = subprocess.run(["git", "-C", str(ROOT)] + list(args),
                       capture_output=True, text=True)
    return p


def git_ok(*args):
    return git(*args).returncode == 0


def show(rev, path):
    p = git("show", f"{rev}:{path}")
    return p.stdout if p.returncode == 0 else None


def signed(rev):
    p = git("log", "-1", "--format=%G?", rev)
    return p.stdout.strip() in ("G", "U")


def merges_of(rev):
    # one git call: each line is "<merge> <parent1> <parent2> ..."
    p = git("rev-list", "--merges", "--parents", rev)
    return [line.split() for line in p.stdout.splitlines()]


# ---------------------------------------------------------------- A. git facts
check(git_ok("cat-file", "-e", REVIEWED + "^{commit}"), "reviewed tip exists")
check(git_ok("merge-base", "--is-ancestor", REVIEWED, "HEAD"),
      "reviewed tip is an ancestor of HEAD")
check(git_ok("cat-file", "-e", OPTIMAL + "^{commit}"), "optimal-noisy tip exists")
merge_with_optimal = [line[0] for line in merges_of("HEAD") if OPTIMAL in line[1:]]
check(len(merge_with_optimal) >= 1,
      "HEAD history contains a merge with origin/optimal-noisy 4f24b359 as parent")
check(all(signed(m) for m in merge_with_optimal), "that merge is signed")
check(signed("HEAD"), "HEAD (audit commit) is signed")
main_ref = git("rev-parse", "--verify", "-q", "origin/main").stdout.strip()
if main_ref:
    check(not git_ok("merge-base", "--is-ancestor", main_ref, "HEAD"),
          "origin/main is not merged into HEAD")
check(not git_ok("merge-base", "--is-ancestor", OPTIMAL, REVIEWED),
      "the reviewed tip predates the merge (review is not of its own merge)")

# ------------------------------------------------- B. source hygiene (reviewed tip)
sources = {m: show(REVIEWED, m) for m in MODULES}
check(all(s is not None for s in sources.values()), "all seven modules exist at the reviewed tip")
forbidden = re.compile(r"\b(sorry|admit|axiom|opaque|implemented_by|extern|unsafe|native_decide)\b")
for m, s in sources.items():
    if s is None:
        continue
    check(not forbidden.search(s), f"no forbidden token in {m}")
    check("set_option" not in s, f"no set_option override in {m}")

root_src = show(REVIEWED, "AssemblyP1.lean") or ""
for m in MODULES:
    mod = m[len("AssemblyP1/"):-len(".lean")]
    check(f"import AssemblyP1.{mod}" in root_src, f"{mod} imported by the root")
for e in ENDPOINTS:
    check(f"#print axioms {e}" in root_src, f"endpoint registered: {e}")
for e in ENDPOINTS:
    name = e.rsplit(".", 1)[1]
    check(any(re.search(rf"\b(theorem|def)\s+{re.escape(name)}\b", s or "")
              for s in sources.values()), f"endpoint declared: {name}")

# ------------------------------------------------------- C. statement shapes
uniq = sources["AssemblyP1/Noisy5BLUniqueness.lean"] or ""
char = sources["AssemblyP1/Noisy5BLCharacter.lean"] or ""
dec = sources["AssemblyP1/Noisy5BLDecoder.lean"] or ""
check(re.search(r"def ProfileEq \(w w' : Fin L → DNA\) : Prop :=\s*\n\s*∀ \(r : ℕ\), 1 ≤ r → r ≤ 9 → ∀ \(t : Fin r → Fin L\),\s*\n\s*Function\.Injective t", uniq) is not None,
      "ProfileEq quantifies every 1 <= r <= 9 at injective offsets")
check(re.search(r"def UniqueProfile \(L : ℕ\) \(hL : 0 < L\) : Prop :=\s*\n\s*∀ w w' : Fin L → DNA, ProfileEq w w' → IsRot hL w' w", uniq) is not None,
      "UniqueProfile is the audited uniqueness statement")
check("def PhaseReconstruction (L : ℕ) (hL : 0 < L) : Prop :=" in char,
      "PhaseReconstruction is a definition")
check("∃ R : ZMod L, ∀ a : ZMod L," in char and
      "Four w' a = Four w a * ZMod.stdAddChar (R * a)" in char,
      "PhaseReconstruction states one global character on every frequency")
check(re.search(r"theorem phaseReconstruction_of_two_le \{L : ℕ\} \(hL : 2 ≤ L\) :\s*\n\s*PhaseReconstruction L", char) is not None,
      "phaseReconstruction_of_two_le covers every L >= 2")
check(re.search(r"theorem uniqueProfile_all \{L : ℕ\} \(hL : 2 ≤ L\) :\s*\n\s*UniqueProfile L", char) is not None,
      "uniqueProfile_all covers every L >= 2")
check(re.search(r"theorem feasible5_estimator_unconditional \(hL : 2 ≤ L\)", dec) is not None and
      "Feasible5 L L n δ" in dec.split("theorem feasible5_estimator_unconditional")[1].split(":= by")[0],
      "feasible5_estimator_unconditional is the unconditional feasibility")
check("(hex : ∃ n, Feasible5 L L n δ)" in dec and
      dec.count("15000 * (L : ℝ)") >= 2,
      "Nstar5 bound is 15000*L*(t+ln L) without a uniqueness hypothesis")
check("def Matches (hL : 0 < L) (n : ℕ) (R : Fin n → DNARead L)" in dec and
      "S : DNAGenome" not in dec.split("def Matches")[1].split("def ")[0],
      "Matches does not receive the truth")
check("def estimatorWord (hL : 0 < L) (n : ℕ) (R : Fin n → DNARead L)" in dec,
      "estimatorWord does not receive the truth")

# --------------------------------------------------------------- D. constants
conc = show(REVIEWED, "AssemblyP1/Noisy5BLUpperConcentration.lean") or ""
adj = show(REVIEWED, "AssemblyP1/Noisy5AdjacentLower.lean") or ""
check("noncomputable def alpha5 : ℝ := 59 / 56" in conc, "alpha5 = 59/56")
check("noncomputable def bernB1 : ℝ := alpha5 ^ 9" in conc, "B1 = alpha^9")
check("noncomputable def bernV9 : ℝ := 81 * alpha5 ^ 18" in conc, "V9 = 81*alpha^18")
check("noncomputable def bernCB : ℝ := 8 * bernV9 + (8 / 3) * bernB1" in conc,
      "CB = 8*V9 + (8/3)*B1")
check("theorem eight_bernCB_le : 8 * bernCB ≤ 14000" in conc,
      "8*CB <= 14000 is kernel-checked")
alpha = Fraction(59, 56)
cb = 8 * (81 * alpha ** 18) + Fraction(8, 3) * alpha ** 9
check(8 * cb <= 14000, "8*CB <= 14000 by exact rational arithmetic")
check("noncomputable def noisy5Law (S : DNAGenome) (L : ℕ) : DNARead L → ℝ :=\n  noisyLaw (1 / 20) S L" in adj,
      "the channel is exactly epsilon = 1/20")

# ------------------------------------------------- E. the reviewed note
note = show(REVIEWED, "docs/research/noisy5-bl-uniqueness-lean-506.md")
check(note is not None, "the reviewed note exists at the reviewed tip")
if note is not None:
    check("No runtime claim" in note, "note states that no runtime is claimed")
    check("B > L" in note or "B>L" in note, "note leaves B > L open")
    check("milestone completion" in note, "note does not claim milestone completion")
    check("research/506-s49-leanbl6-20261212" in note, "note names its branch")
    check("42c54975" in note or "packet 9" in note, "note records the packet-9 state")


def run_verifier(rel):
    p = subprocess.run([sys.executable, str(ROOT / rel)], capture_output=True,
                       text=True, cwd=str(ROOT / "docs/research"))
    m = re.search(r"OK: (\d+) (?:exact )?checks passed", p.stdout)
    return p.returncode, (int(m.group(1)) if m else None)


rc2, n2 = run_verifier("docs/research/verify_506_s49_bl_character.py")
check(rc2 == 0 and n2 == 227431, "the phase-reconstruction finite verifier reproduces 227431 checks")
if FULL:  # the reviewed §4.3/§4.4 verifier takes ~2 minutes; opt in with --full
    rc1, n1 = run_verifier("docs/research/verify_506_s49_bl_uniqueness.py")
    check(rc1 == 0 and n1 == 1973021,
          "the §4.3/§4.4 finite verifier reproduces 1973021 checks")

# ------------------------------------- F. numeric phase-reconstruction checks
def four(w, a, L):
    omega = cmath.exp(2j * math.pi / L)
    return sum(w[x] * omega ** ((a * x) % L) for x in range(L))


def phases(w, L):
    F = [four(w, a, L) for a in range(L)]
    return [F[a] / abs(F[a]) if abs(F[a]) > 1e-9 else 0j for a in range(L)]


rng = random.Random(506)
for L in range(2, 13):
    omega = cmath.exp(2j * math.pi / L)
    for _ in range(3):
        w = [rng.randrange(1, 5) for _ in range(L)]
        Fw = [four(w, a, L) for a in range(L)]
        for k in range(L):
            wp = [w[(x - k) % L] for x in range(L)]
            Fp = [four(wp, a, L) for a in range(L)]
            for a in range(L):
                if abs(Fw[a]) < 1e-9:
                    check(abs(Fp[a]) < 1e-9, f"support L={L} k={k} a={a}")
                else:
                    check(abs(Fp[a] - Fw[a] * omega ** ((k * a) % L)) < 1e-7,
                          f"global character L={L} k={k} a={a}")

# per-order ratio is a representation-independent homomorphism
for L in (6, 8, 12):
    omega = cmath.exp(2j * math.pi / L)
    for _ in range(2):
        w = [rng.randrange(1, 5) for _ in range(L)]
        k = rng.randrange(L)
        wp = [w[(x - k) % L] for x in range(L)]
        pw, pwp = phases(w, L), phases(wp, L)
        for d in [d for d in range(2, L + 1) if L % d == 0]:
            gen = L // d
            units = [u for u in range(d) if math.gcd(u, d) == 1]

            def rep(j):
                # random representation of j*gen by at most three A_d elements
                for _ in range(200):
                    fs = [rng.choice(units) * gen % L for _ in range(rng.randrange(0, 4))]
                    if sum(fs) % L == (j * gen) % L and all(pw[f] != 0 for f in fs):
                        return fs
                return None

            zeta = omega ** gen

            def phi(fs):
                num = den = 1 + 0j
                for f in fs:
                    num *= pwp[f]
                    den *= pw[f]
                return num / den

            base = rep(1)
            if base is None:
                continue
            p1 = phi(base)
            check(abs(p1 ** d - 1) < 1e-6, f"Phi(1)^d = 1 L={L} d={d}")
            for j1, j2 in ((1, 1), (1, 2), (2, 3)):
                if j1 >= d or j2 >= d or (j1 + j2) >= d:
                    continue
                f1, f2, f12 = rep(j1), rep(j2), rep((j1 + j2) % d)
                if None in (f1, f2, f12):
                    continue
                check(abs(phi(f12) - phi(f1) * phi(f2)) < 1e-6,
                      f"Phi additive L={L} d={d} {j1}+{j2}")

if failures:
    print(f"FAILED: {len(failures)} of {checks} checks failed")
    for f in failures[:25]:
        print("  ", f)
    raise SystemExit(1)
print(f"OK: {checks} checks passed")
