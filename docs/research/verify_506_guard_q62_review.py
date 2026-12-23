#!/usr/bin/env python3
"""Independent audit verifier for the q62 RAM18/RAM22/RAM24 3<=u re-thread.

Stdlib only, no randomness. Pins the key q62 claims by exact normalized
declaration statements and a small mutation suite.
"""
from __future__ import annotations
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
NOTE = HERE / "lean-506-guard-q62-506.md"
MAP = HERE / "m2-gap-map-506.md"
ASM = ROOT / "AssemblyP1.lean"

CHECKS = 0
MUTS = 0

class Fail(Exception):
    pass

def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)

def strip_comments(s: str) -> str:
    out=[]; i=0; n=len(s)
    while i<n:
        if s.startswith('/-', i):
            d=1; i+=2
            while i<n and d:
                if s.startswith('/-', i): d+=1; i+=2
                elif s.startswith('-/', i): d-=1; i+=2
                else: i+=1
            out.append(' ')
        elif s.startswith('--', i):
            j=s.find('\n', i); i=n if j<0 else j
        else:
            out.append(s[i]); i+=1
    return ''.join(out)

def norm(s): return ' '.join(s.split())

def decls(code):
    res=[]
    for m in re.finditer(r"^[ \t]*(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped)\s+)*(theorem|lemma)\s+([A-Za-z0-9_']+)(?![A-Za-z0-9_'])", code, re.M):
        name=m.group(2); i=m.end(); depth=0
        while i < len(code):
            c=code[i]
            if c in '([{': depth+=1
            elif c in ')]}': depth-=1
            elif depth==0 and code.startswith(':=', i): break
            i+=1
        else:
            raise Fail(f'unterminated {name}')
        res.append((name, norm(code[m.start():i])))
    return res

def defs(code):
    bad=[]
    for m in re.finditer(r"^[ \t]*(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped)\s+)*(def|instance|structure|class|inductive|abbrev|example|axiom|constant|opaque)\b", code, re.M):
        rest=code[m.end():].lstrip(); bad.append(rest.split(None,1)[0] if rest else '<unnamed>')
    return bad

def load(p): 
    ok(p.exists(), f'missing {p}')
    return p.read_text()

M18 = [
("sUMYes_runsW_any","theorem sUMYes_runsW_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ) (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hin1 : SupIn t1 L n u B2 rb gb g rr) (hN2 : regVal t1 uN = n) (hL2r : regVal t1 uL = L) (hU2 : regVal t1 uV = u) (hsave1 : regVal t1 rSave = cb) (hCnt1 : CntMem t1 cb (fun a => readCount g a)) (hAcc1 : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hfits : VumFits n L u rr g) : ∃ t K, Runs sUMYes t1 t K ∧ K ≤ L * (974 * n + 7222) + 560 ∧ regVal t outOK = (if umSmallConjOK hn hL0 u g rr && smallLinOK hn hL0 hL2 u g rr then 1 else 0)"),
("sConj_runsW_any","theorem sConj_runsW_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ) (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hin : SupIn st L n u B2 rb gb g rr) (hNr : regVal st uN = n) (hUr : regVal st uV = u) (hCntG : regVal st uCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hfits : VumFits n L u rr g) : ∃ t K, Runs sConjCode st t K ∧ K ≤ L * (974 * n + 7222) + 669 ∧ regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 1 else 0)"),
("sUMYes_runs_any","theorem sUMYes_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ) (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hin1 : SupIn t1 L n u B2 rb gb g rr) (hN2 : regVal t1 uN = n) (hL2r : regVal t1 uL = L) (hU2 : regVal t1 uV = u) (hsave1 : regVal t1 rSave = cb) (hCnt1 : CntMem t1 cb (fun a => readCount g a)) (hAcc1 : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hfits : VumFits n L u rr g) : ∃ t K, Runs sUMYes t1 t K ∧ K ≤ L * (974 * n + 7222) + 560 ∧ regVal t outOK = (if umSmallConjOK hn hL0 u g rr && smallLinOK hn hL0 hL2 u g rr then 1 else 0)"),
("sConj_runs_any","theorem sConj_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ) (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hin : SupIn st L n u B2 rb gb g rr) (hNr : regVal st uN = n) (hUr : regVal st uV = u) (hCntG : regVal st uCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hfits : VumFits n L u rr g) : ∃ t K, Runs sConjCode st t K ∧ K ≤ L * (974 * n + 7222) + 669 ∧ regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 1 else 0)"),
]
M22=[
("sBranch_runs_any","theorem sBranch_runs_any {L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17) (hgate34 : gate L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hin : SupIn st L n u B2 rb gb g rr) (hNr : regVal st 0 = n) (hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hAccW : n * L + 12 < 2 ^ width n L) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs sBranchCode st t K ∧ K ≤ 200000 * (n * L + 1) ∧ regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)"),
("lGuard_runs_any","theorem lGuard_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (hgate : gate L u n = true) (hgate34 : gate L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧ regVal t outOK = (if L ≤ 17 then (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) else (if allOK L n u hn hL0 g rr then 1 else 0))"),
]
M24=[
("sBranch_runsW_any","theorem sBranch_runsW_any {L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) (hin : SupIn st L n u B2 rb gb g rr) (hNr : regVal st 0 = n) (hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb) (hCnt : CntMem st cb (fun a => readCount g a)) (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)) (hAccW : n * L + 12 < 2 ^ width n L) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs sBranchCode st t K ∧ K ≤ 200000 * (n * L + 1) ∧ regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)"),
("lGuard_runsW_any","theorem lGuard_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧ regVal t outOK = (if L ≤ 17 then (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) else (if allOK L n u hn hL0 g rr then 1 else 0))"),
]

MODS=[
 (ROOT/'AssemblyP1/Noisy5BLGuardVUMChain18.lean', M18, ["import AssemblyP1.Noisy5BLGuardRAM18","import AssemblyP1.Noisy5BLGuardVUM"], ["umSmallStage_runs_any"]),
 (ROOT/'AssemblyP1/Noisy5BLGuardVUMChain22.lean', M22, ["import AssemblyP1.Noisy5BLGuardRAM22","import AssemblyP1.Noisy5BLGuardVUMChain18","import AssemblyP1.Noisy5BLGuardVUMChain21"], ["sConj_runs_any","bndGuard_runs_any"]),
 (ROOT/'AssemblyP1/Noisy5BLGuardVUMChain24.lean', M24, ["import AssemblyP1.Noisy5BLGuardRAM24","import AssemblyP1.Noisy5BLGuardVUMChain18","import AssemblyP1.Noisy5BLGuardVUMChain21","import AssemblyP1.Noisy5BLGuardCapstone"], ["sConj_runsW_any","bndGuard_runs_any","vumFits_at_u34_of_gateSmall_any"]),
]

REG=[
 "import AssemblyP1.Noisy5BLGuardVUMChain18",
 "import AssemblyP1.Noisy5BLGuardVUMChain22",
 "import AssemblyP1.Noisy5BLGuardVUMChain24",
 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain18.sUMYes_runsW_any",
 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain18.sConj_runsW_any",
 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain18.sUMYes_runs_any",
 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain18.sConj_runs_any",
 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain22.sBranch_runs_any",
 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain22.lGuard_runs_any",
 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain24.sBranch_runsW_any",
 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain24.lGuard_runsW_any",
]

BANNED=["sorry","admit","axiom","native_decide","implemented_by","unsafe","opaque","extern","partial","constant"]


def check_module(path, expected, imports, calls, src=None):
    src = load(path) if src is None else src
    code = strip_comments(src)
    ds = decls(code)
    names=[n for n,_ in ds]
    ok(names == [n for n,_ in expected], f'{path.name} names {names}')
    ok(len(names)==len(set(names)), f'{path.name} dup')
    ok(defs(code)==[], f'{path.name} non-theorem decls {defs(code)}')
    for b in BANNED:
        ok(re.search(rf'\b{re.escape(b)}\b', code) is None, f'{path.name} banned {b}')
    for (gn,gs),(en,es) in zip(ds,expected):
        ok(gn==en and gs==norm(es), f'{path.name} stmt mismatch {en}')
    for imp in imports: ok(imp in code, f'{path.name} missing {imp}')
    for c in calls: ok(c in code, f'{path.name} missing call {c}')
    ok('6 ≤ u' not in code and '6 <= u' not in code, f'{path.name} still has 6 <= u')
    ok('3 ≤ u' in code, f'{path.name} missing 3 <= u')
    return src


def check_map_and_note(note_text=None, map_text=None):
    note = load(NOTE) if note_text is None else note_text
    gmap = load(MAP) if map_text is None else map_text
    ok('E43 stays OPEN' in note, 'note must say E43 stays OPEN')
    for s in ["sUMYes_runsW_any","sConj_runs_any","sBranch_runs_any","lGuard_runsW_any","200000 * (n * L + 1)","400000 * (n * L + 1)","L (974 n + 7222) + 560","L (974 n + 7222) + 669","59 binder sites in 19 modules","vumFits_at_u34_of_gateSmall_any","bndGuard_runs_any","umSmallStage_runs_any"]:
        ok(s in note, f'note missing {s}')
    m = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", gmap)
    ok(m is not None, 'E43 entry missing')
    block=m.group(1)
    fields={}
    for key in ["NODE","LABEL","NOTE","AUDIT","AUDIT-STATUS","STATUS"]:
        ms=re.findall(rf"(?m)^{key}:\s*(.*)$", block)
        ok(len(ms)==1, f'E43 {key} count {len(ms)}')
        fields[key]=ms[0].strip()
    ok(fields['LABEL']=='OPEN', 'E43 not OPEN')
    ok('lean-506-guard-q62-review-506.md' in fields['AUDIT'], 'audit not q62 review')
    ok('PASS with repairs R-Q62-1, E43 stays OPEN' in fields['AUDIT-STATUS'], 'audit status wrong')
    ok('lean-506-guard-q62-506.md' in fields['NOTE'], 'note ref wrong')
    note_status = re.search(r'(?m)^STATUS:\s*(<<.*?>>)\s*$', note)
    ok(note_status is not None, 'note status missing')
    ok(fields['STATUS']==note_status.group(1), 'status mismatch')
    ok('q62 re-threads RAM18/RAM22/RAM24 at 3 <= u' in fields['STATUS'], 'status missing q62')
    return note, gmap


def run_all(mod_override=None, note_text=None, map_text=None, asm_text=None):
    for path, expected, imports, calls in MODS:
        src = None if not mod_override or path not in mod_override else mod_override[path]
        check_module(path, expected, imports, calls, src=src)
    asm = load(ASM) if asm_text is None else asm_text
    for line in REG: ok(line in asm, f'assembly missing {line}')
    check_map_and_note(note_text, map_text)


def mutate(name, fn):
    global MUTS
    MUTS += 1
    try:
        fn()
    except Fail:
        return
    raise Fail(f'mutation survived: {name}')


def main():
    run_all()
    accepted=CHECKS
    base={p: load(p) for p,_,_,_ in MODS}
    note=load(NOTE); gmap=load(MAP); asm=load(ASM)
    p18=ROOT/'AssemblyP1/Noisy5BLGuardVUMChain18.lean'
    p22=ROOT/'AssemblyP1/Noisy5BLGuardVUMChain22.lean'
    p24=ROOT/'AssemblyP1/Noisy5BLGuardVUMChain24.lean'

    mutate('18 cost 560', lambda: run_all({p18: base[p18].replace('L * (974 * n + 7222) + 560','L * (974 * n + 7222) + 559',1)}, note, gmap, asm))
    mutate('18 hu weakened', lambda: run_all({p18: base[p18].replace('(hu : 3 ≤ u)','(hu : 2 ≤ u)')}, note, gmap, asm))
    mutate('22 cost 200000', lambda: run_all({p22: base[p22].replace('200000 * (n * L + 1)','199999 * (n * L + 1)')}, note, gmap, asm))
    mutate('22 drops bndGuard_runs_any', lambda: run_all({p22: base[p22].replace('bndGuard_runs_any','bndGuard_runs')}, note, gmap, asm))
    mutate('24 drops vumFits_any', lambda: run_all({p24: base[p24].replace('vumFits_at_u34_of_gateSmall_any','vumFits_at_u34_of_gateSmall')}, note, gmap, asm))
    mutate('24 adds private def', lambda: run_all({p24: base[p24] + "\nprivate def sneaky : Nat := 1\n"}, note, gmap, asm))
    mutate('24 changes out reg', lambda: run_all({p24: base[p24].replace('regVal t outOK =','regVal t rSave =',1)}, note, gmap, asm))
    mutate('reg missing', lambda: run_all(None, note, gmap, asm.replace('#print axioms AssemblyP1.Noisy5BLGuardVUMChain24.lGuard_runsW_any\n','')))
    mutate('label closed', lambda: run_all(None, note, gmap.replace('ENTRY E43\nNODE: Psi_U worst-case O(nL) runtime in a cost model\nLABEL: OPEN','ENTRY E43\nNODE: Psi_U worst-case O(nL) runtime in a cost model\nLABEL: PROVED-AUDITED',1), asm))
    mutate('status loses open', lambda: run_all(None, note.replace('E43 stays OPEN','E43 CLOSED'), gmap.replace('E43 stays OPEN','E43 CLOSED'), asm))
    mutate('audit status wrong', lambda: run_all(None, note, gmap.replace('PASS with repairs R-Q62-1, E43 stays OPEN','PASS, E43 stays OPEN',1), asm))
    mutate('note loses count', lambda: run_all(None, note.replace('59 binder sites in 19 modules','58 binder sites in 19 modules'), gmap, asm))

    print(f'OK: {accepted} checks, {MUTS} mutations rejected')

if __name__=='__main__':
    try:
        main()
    except Fail as e:
        print(f'FAIL: {e}')
        sys.exit(1)
