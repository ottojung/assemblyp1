#!/usr/bin/env python3
"""Finite verifier for the leanm3next-506 audit.

Checks, on the working tree:
  1. No actual `sorry`/`admit` tactics or `axiom` declarations in AssemblyP1/*.lean.
  2. AssemblyP1.lean contains #print axioms lines.
  3. Reports counts.
"""
import os, re, sys

def strip_block_comments(text):
    return re.sub(r'/-.*?-/', '', text, flags=re.S)

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ap = os.path.join(root, 'AssemblyP1')
files = []
for dp, _, fs in os.walk(ap):
    for f in fs:
        if f.endswith('.lean'):
            files.append(os.path.join(dp, f))

real = []
for fp in files:
    txt = open(fp, encoding='utf-8', errors='replace').read()
    txt2 = strip_block_comments(txt)
    for line in txt2.splitlines():
        code = line.split('--', 1)[0]
        if re.search(r'\baxiom\s+[A-Za-z_]', code):
            real.append((fp, 'axiom-decl', line.strip()))
        for kw in ('sorry', 'admit'):
            if re.search(r'(?<![`A-Za-z_])' + kw + r'(?![`A-Za-z_])', code):
                if 'admit both' in code or 'does not admit' in code or 'not admit' in code:
                    continue
                if 'sorry/admit' in code:
                    continue
                real.append((fp, kw, line.strip()))

root_text = open(os.path.join(root, 'AssemblyP1.lean'), encoding='utf-8', errors='replace').read()
print_axioms = root_text.count('#print axioms')

print(f"lean files scanned: {len(files)}")
print(f"real sorry/admit/axiom hits: {len(real)}")
print(f"#print axioms in AssemblyP1.lean: {print_axioms}")
if real:
    for r in real[:20]:
        print("HIT:", r)
    sys.exit(1)
if print_axioms == 0:
    print("ERROR: no #print axioms in AssemblyP1.lean")
    sys.exit(1)
print("PASS (source-level)")
