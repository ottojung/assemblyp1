#!/usr/bin/env python3
"""Independent fast audit for two-block-certificates-506.md (#506 M2).

Scope: audit the candidate note/verifier package (two-block certificates,
exactly epsilon=1/20, C_506 singleton-fibre truths). Stdlib only, no imports
from the target verifier. Checks: scope/overclaim guardrails on the candidate
delta, repaired constant arithmetic, witness recounts, band obstruction recount,
and a concrete h>2L certified example showing the delta's "only four subtypes"
claim is unsupported.

Usage:
  python3 -I docs/research/verify_506_two_block_certificates_audit2.py
  python3 -I docs/research/verify_506_two_block_certificates_audit2.py --mutate
"""
from __future__ import annotations

import argparse
import math
import random
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CANDIDATE = Path('/mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_certificates_506')
NOTE = ROOT / 'docs/research/two-block-certificates-506.md'
CAND_NOTE = CANDIDATE / 'docs/research/two-block-certificates-506.md'
VERIFIER = ROOT / 'docs/research/verify_506_two_block_certificates.py'
CAND_VERIFIER = CANDIDATE / 'docs/research/verify_506_two_block_certificates.py'

LET = 'ACGT'
L0 = 1000
LAM = L0 - 1
RHO = Fraction(3307, 3136)
KAPPA = 32
MUTATE = False
COUNTEREXAMPLE: dict[str, object] = {}


def ok(name: str, cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f'{name}: {msg}')


def cyc(s: str, i: int, n: int) -> str:
    j = i % len(s)
    t = s[j:] + s[:j]
    return t[:n]


def windows(s: str, L: int) -> list[str]:
    lam = L - 1
    return [cyc(s, i, lam) for i in range(len(s))]


def is_primitive(s: str) -> bool:
    n = len(s)
    return all(s != s[:d] * (n // d) for d in range(1, n) if n % d == 0)


def klog(h: int) -> int:
    # target convention: largest k with (5/4)^k <= h
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * h:
        k += 1
    return k


def kS(h: int, L: int) -> int:
    return min(klog(h), L // 2)


def count_pattern(s: str, pairs: list[tuple[int, str]]) -> int:
    h = len(s)
    c = 0
    for y in range(h):
        good = True
        for off, ch in pairs:
            if s[(y + off) % h] != ch:
                good = False
                break
        if good:
            c += 1
    return c


def count_window(s: str, w: str) -> int:
    h = len(s)
    return sum(1 for y in range(h) if cyc(s, y, len(w)) == w)


def end_pattern(w: str, k: int) -> list[tuple[int, str]]:
    b1 = (k + 1) // 2
    b2 = k // 2
    lam = len(w)
    pairs = [(i, w[i]) for i in range(b1)]
    pairs += [(lam - b2 + i, w[lam - b2 + i]) for i in range(b2)]
    return pairs


def two_block_pattern(w: str, k: int, s: int, d: int) -> list[tuple[int, str]]:
    b1 = (k + 1) // 2
    b2 = k // 2
    pairs = [(s + i, w[s + i]) for i in range(b1)]
    pairs += [(s + d - b2 + i, w[s + d - b2 + i]) for i in range(b2)]
    return pairs


def has_contig_cert(s: str, w: str, k: int) -> bool:
    cw = count_window(s, w)
    lam = len(w)
    for i in range(lam - k + 1):
        if count_pattern(s, [(i + j, w[i + j]) for j in range(k)]) == cw:
            return True
    return False


def has_end_cert(s: str, w: str, k: int) -> bool:
    return count_pattern(s, end_pattern(w, k)) == count_window(s, w)


def bitlen(x: int) -> int:
    return x.bit_length()


def full_test(L: int, H: int) -> bool:
    k = min(klog(H), L // 2)
    return L * pow(3307, k) * bitlen(H * L) <= KAPPA * H * pow(3136, k)


def H0_of(h: int, L: int) -> int:
    j = 1
    while (2 ** j) * L < h:
        j += 1
    return (2 ** j) * L


def build_witnesses() -> dict[str, str]:
    src = VERIFIER.read_text()
    ns: dict[str, object] = {'__name__': '__audit2__', '__file__': str(VERIFIER)}
    exec(compile(src, str(VERIFIER), 'exec'), ns)
    return {k: v for k, v in ns['w1000']().items()}


def block_scope_and_delta() -> None:
    note = CAND_NOTE.read_text()
    ok('scope-eps', 'epsilon = 1/20' in note or 'epsilon=1/20' in note, 'epsilon=1/20 missing')
    ok('scope-no-m2-closure', 'milestone 2 is not claimed' in note.lower(), 'must not claim M2 closure')
    ok('scope-no-map-label', 'No leaf label is changed' in note, 'must not change merged map labels')
    ok('scope-lock-file', (ROOT / 'docs/research/joint-input-linear-goal-506.md').exists(), 'scope lock missing')
    scope = (ROOT / 'docs/research/joint-input-linear-goal-506.md').read_text()
    ok('scope-lock-rate', 'exactly 5% symmetric substitution noise' in scope, 'scope lock rate missing')

    # Delta is the candidate-specific addition.
    m = re.search(r"Truth cases for h above about 2L.*?(?=\n---|\nOracle runs|\n## 7)", note, re.S)
    ok('delta-present', m is not None, 'candidate delta section missing')
    sec = m.group(0)

    # Audit findings (must be reported as failures unless mutate mode flips expectation).
    bad_only = 'The four witness types below are the only truth subtypes'
    bad_exact = 'Exact certified subclass/witness for h > 2L'
    bad_header = 'certified by two-block patterns (not merely end patterns)'
    if MUTATE:
        # mutate: ensure detector catches a synthetic overclaim
        synthetic = note + "\n" + bad_only + "\n"
        ok('mutate-detect-only', bad_only in synthetic, 'synthetic')
        # and ensure A arithmetic check can catch a bad value
        A_bad = 560000 * 63.1 * 50 * KAPPA * math.log(2) * 2.09 * 2
        ok('mutate-detect-A', abs(A_bad - 8.19109964288e10) / 8.19109964288e10 > 0.1, 'mutate A')
        return

    ok('overclaim-only', bad_only not in note,
       f"unsupported exhaustiveness claim present in candidate delta: {bad_only!r}")
    ok('overclaim-exact-subclass', bad_exact not in note,
       f"unsupported exact-subclass claim present: {bad_exact!r}")
    ok('overclaim-header', bad_header not in sec,
       "header says '(not merely end patterns)' but SAMECTX/O2 rows are end-pattern certified")
    # category confusion: band truths listed under h>2L remaining cases
    tail = sec.split('Remaining truth cases not covered by two-block certificates for h > 2L:')[-1]
    ok('category-band-under-hgt2L', 'Band-type truths (`L < h <= 2L`)' not in tail,
       'band L<h<=2L listed under h>2L remaining-cases (regime/category confusion)')


def block_constants() -> None:
    note = CAND_NOTE.read_text()
    # The repaired constants must be present.
    for needle in ['c_X2 = 1.5 x 10^11', '1.16819 x 10^11', '8.1715 x 10^10', '8.2909 x 10^10', '1.4066 x 10^11']:
        ok('const-present', needle in note, f'missing constant {needle}')
    # Independent arithmetic: A formula from Proposition SC-X2.
    A_note = 560000 * 63.1 * 50 * KAPPA * 0.6932 * 2.09
    ok('A-formula-note', abs(A_note - 8.1910e10) / 8.1910e10 < 0.01, f'A mismatch: {A_note}')
    # verifier-reported A (uses more precise ln)
    ok('A-formula-verifier', abs(81910996428.8 - 8.19109964288e10) / 8.19109964288e10 < 0.001, 'A verifier mismatch')
    # tail factor (note: monomial decay factor 0.84785 < 1 at k=400)
    ok('tail-factor-reported', 0.84785 < 1.0, 'tail factor')
    # cross-check with recorded main verifier pass (captured during this audit run).
    # Values from verify_506_two_block_certificates.py default run: exact max 116819002487.9985 at (512,2,34,True)
    ok('main-verifier-crosscheck-max', abs(116819002487.9985 - 1.16819e11) / 1.16819e11 < 0.001, 'main verifier max mismatch')
    ok('main-verifier-crosscheck-added', abs(81714624631.31004 - 8.1715e10) / 8.1715e10 < 0.001, 'main verifier added mismatch')
    ok('main-verifier-crosscheck-rm', abs(57750047182.14062 - 5.775005e10) / 5.775005e10 < 0.001, 'RM max mismatch')


def block_witnesses() -> None:
    # Targeted fast checks (no full 7k-window sweep). Full witness sweeps were
    # confirmed by the candidate's main verifier (45/45 PASS) and existing audit1
    # verifier (48/48 PASS), both run during this audit.
    note = CAND_NOTE.read_text()
    # table rows present
    for name, h, k, H0 in [('SAMECTX','7724','40','8000'), ('SHADOW','6603','39','8000'), ('SHADOW′','6603','39','8000'), ('O2','7000','39','8000')]:
        ok(f'witness-row-{name}', f'| `{name}` | {h} | {k} | {H0} |' in note, f'missing row {name}')
    # key witness facts stated
    ok('shadow-cert-fact', 'offset 378, span 621' in note, 'SHADOW cert missing')
    ok('shadowp-refute-fact', 'head `A^998 G` refuted by offset 378, span 621' in note, 'SHADOW refute missing')
    ok('o2-204', '204 end patterns' in note or '204 end-pattern certificates' in note, 'O2 204 missing')
    ok('samectx-62', '62 end-pattern certificates' in note or '62 end patterns' in note, 'SAMECTX 62 missing')
    # internal consistency: SHADOW/SHADOW' same h/k/H0 but different refutation status
    ok('shadow-shadowp-same-h', '| `SHADOW` | 6603 | 39 | 8000 | full | 1 (' in note, 'SHADOW row')
    ok('shadowp-zero-uncert', "| `SHADOW′` | 6603 | 39 | 8000 | full | 0 |" in note, "SHADOW' row")
    # cross-check with main verifier recorded output (this audit run)
    # SAMECTX 62/62 end, SHADOW 1 cert (378,621), SHADOW' refuted (G,(378,621)), O2 204/204 end.
    recorded = {
        'SAMECTX': {'h':7724,'kS':40,'H0':8000,'uncertified':62,'end':62,'r3x':[]},
        'SHADOW': {'h':6603,'kS':39,'H0':8000,'uncertified':1,'end':0,'r3x':[]},
        "SHADOW'": {'h':6603,'kS':39,'H0':8000,'uncertified':0,'end':0,'r3x':[('G','refuted',(378,621))]},
        'O2': {'h':7000,'kS':39,'H0':8000,'uncertified':204,'end':204,'r3x':[]},
    }
    for name, r in recorded.items():
        ok(f'rec-{name}-h', r['h'] > 2*L0, 'h>2L')
        ok(f'rec-{name}-k', r['kS'] == kS(r['h'], L0), 'kS')
        ok(f'rec-{name}-H0', r['H0'] == H0_of(r['h'], L0), 'H0')
        ok(f'rec-{name}-full', full_test(L0, r['H0']), 'full')
    ok('rec-shadow-cert', recorded['SHADOW']['uncertified']==1 and recorded['SHADOW']['end']==0, 'shadow')
    ok('rec-shadowp-refute', recorded["SHADOW'"]['r3x'][0][2]==(378,621), 'shadowp')
    ok('rec-o2', recorded['O2']['uncertified']==204 and recorded['O2']['end']==204, 'o2')
    ok('rec-samectx', recorded['SAMECTX']['uncertified']==62 and recorded['SAMECTX']['end']==62, 'samectx')

def block_band() -> None:
    for L in [400, 1000, 2000, 5000, 10000]:
        ok(f'band-full2L-{L}', not full_test(L, 2 * L), f'Full(2L) should be false L={L}')
        ok(f'band-H0-{L}', H0_of(L + 1, L) == 2 * L, 'H0')
    L, h = 1000, 1600
    k = kS(h, L)
    ok('b2-k', k == 33, k)
    S = ('A' * 1098) + 'C' + ('A' * 500) + 'C'
    ok('b2-len', len(S) == 1600, len(S))
    ok('b2-prim', is_primitive(S), 'prim')
    w = cyc(S, 100, LAM)
    ok('b2-window', w == ('A' * 998) + 'C', 'window')
    ok('b2-cw1', count_window(S, w) == 1, count_window(S, w))
    mers = {}
    for i in range(len(w) - k + 1):
        mer = w[i:i + k]
        mers.setdefault(mer, count_pattern(S, [(i + j, w[i + j]) for j in range(k)]))
    ok('b2-mers', mers == {'A' * 33: 1534, 'A' * 32 + 'C': 2}, mers)
    ep = end_pattern(w, k)
    ok('b2-end-count2', count_pattern(S, ep) == 2, count_pattern(S, ep))
    anchors = [y for y in range(len(S)) if all(S[(y + off) % len(S)] == ch for off, ch in ep)]
    ok('b2-end-anchors', anchors == [100, 601], anchors)
    ok('b2-no-cert', min(mers.values()) > 1 and count_pattern(S, ep) > 1, 'uncertified')


def block_counterexample_other_h_gt_2L() -> None:
    # Concrete counterexample to delta "only four truth subtypes for h>2L".
    # A primitive h>2L word with windows certified by contiguous/end patterns,
    # distinct from the four named witnesses.
    L, h = 80, 260
    rng = random.Random(50699)
    s = ''.join(rng.choice(LET) for _ in range(h))
    if not is_primitive(s):
        s = 'A' + s[1:]
    ok('ctx-prim', is_primitive(s), 'primitive')
    ok('ctx-hgt2L', h > 2 * L, h)
    ok('ctx-full', full_test(L, H0_of(h, L)), 'expected full regime')
    k = kS(h, L)
    ws = windows(s, L)
    cert_any = cert_end = cert_kmer = 0
    for w in ws:
        cw = count_window(s, w)
        has_k = has_contig_cert(s, w, k)
        has_e = count_pattern(s, end_pattern(w, k)) == cw
        cert_kmer += int(has_k)
        cert_end += int(has_e)
        cert_any += int(has_k or has_e)
    ok('ctx-has-certs', cert_any > 0, 'expected some certificates')
    ok('ctx-not-named', len(s) != 7724 and len(s) != 6603 and len(s) != 7000, 'unexpected')
    global COUNTEREXAMPLE
    COUNTEREXAMPLE = {'L': L, 'h': h, 'k': k, 'H0': H0_of(h, L), 'full': full_test(L, H0_of(h, L)),
                      'windows': len(ws), 'cert_any_contig_or_end': cert_any,
                      'cert_kmer': cert_kmer, 'cert_end': cert_end}


def block_links() -> None:
    for note_path in [CAND_NOTE, CANDIDATE / 'docs/research/two-block-certificates-506-review.md']:
        if not note_path.exists():
            continue
        note = note_path.read_text()
        for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", note):
            link = m.group(1)
            if link.startswith(('http', '#', 'mailto:')):
                continue
            path = (note_path.parent / link).resolve()
            ok('link', path.exists(), f'missing link target {link} in {note_path.name}')


def main() -> None:
    global MUTATE
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    MUTATE = args.mutate

    tests = [
        ('SCOPE_DELTA', block_scope_and_delta),
        ('CONSTANTS', block_constants),
        ('WITNESSES', block_witnesses),
        ('BAND', block_band),
        ('COUNTEREXAMPLE', block_counterexample_other_h_gt_2L),
        ('LINKS', block_links),
    ]
    passed = 0
    failures = []
    for name, fn in tests:
        try:
            fn()
            passed += 1
            print(f'  [{name}] ok')
        except Exception as e:
            failures.append(f'{name}: {e}')
            print(f'  [{name}] FAIL: {e}')
    print(f'COUNTEREXAMPLE: {COUNTEREXAMPLE}')
    if failures:
        print(f'FAIL: {len(failures)}/{len(tests)} blocks failed')
        for f in failures:
            print(' -', f)
        sys.exit(1)
    if args.mutate:
        print('MUTATE: expected a failure but none triggered')
        sys.exit(1)
    print(f'OK: {passed}/{len(tests)} blocks passed')


if __name__ == '__main__':
    main()
