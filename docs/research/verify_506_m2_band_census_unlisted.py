#!/usr/bin/env python3
"""Faithful branch tests for the unlisted M2 band-census candidate (#506).

Scope-locked: epsilon=1/20 only, band L < h < 2L, primitive circular
singleton own-length L-spectrum fibre truths. This is a finite check of one
sampled candidate; not a proof and not a milestone-2 closure claim.

Target: the unlisted sampled candidate from m2-band-census-506.md
(near-period-3-e4, L=456, h=480, dmin=2). The audit recommendation
(m2-band-census-506-audit-repair.md) asks for faithful real NPOW0/H_MR/GEM
branch tests and a separate C_506 singleton-fibre membership check before any
witness claim.

Run:
  python3 -I docs/research/verify_506_m2_band_census_unlisted.py
  python3 -I docs/research/verify_506_m2_band_census_unlisted.py --mutate
"""
from __future__ import annotations

import argparse
import math
import random
import subprocess
import tempfile
import os
from collections import Counter

ALPH = "ACGT"


def bitlen(x: int) -> int:
    return int(x).bit_length()


def canonical_rotation(s: str) -> str:
    h = len(s)
    best = s
    for r in range(1, h):
        t = s[r:] + s[:r]
        if t < best:
            best = t
    return best


def is_primitive(s: str) -> bool:
    n = len(s)
    return (s + s).find(s, 1) == n


def hamming(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def window_at(s: str, i: int, L: int) -> str:
    h = len(s)
    i %= h
    return s[i:i + L] if i + L <= h else s[i:] + s[:(i + L) % h]


def cyclic_windows(s: str, L: int) -> list[str]:
    return [window_at(s, i, L) for i in range(len(s))]


# --- reproduce the exact census candidate (deterministic) ---

def random_word(n: int, rng: random.Random) -> str:
    return ''.join(rng.choice(ALPH) for _ in range(n))


def near_constant_word(h: int, rng: random.Random, defects: int, base: str = 'A') -> str:
    s = [base] * h
    pos = rng.sample(range(h), min(defects, h))
    others = [c for c in ALPH if c != base]
    for i in pos:
        s[i] = rng.choice(others)
    return ''.join(s)


def near_power_word(base: str, p: int, rng: random.Random, edits_per_copy: int) -> str:
    blocks = [list(base) for _ in range(p)]
    for k in range(1, p):
        for _ in range(edits_per_copy):
            i = rng.randrange(len(base))
            blocks[k][i] = rng.choice(ALPH)
    return ''.join(''.join(b) for b in blocks)


def generate_candidates(L: int, h: int, rng: random.Random, n_random: int):
    out = []
    for _ in range(n_random):
        out.append((random_word(h, rng), 'random'))
    for d in [1, 2, 4, 8, 20]:
        out.append((near_constant_word(h, rng, d, 'A'), f'near-constant-{d}def'))
    for p in [2, 3, 5]:
        base = random_word(p, rng)
        copies = (h + p - 1) // p
        s = (base * copies)[:h]
        out.append((s, f'exact-period-{p}'))
        for e in [1, 4, 16]:
            t = list(s)
            for _ in range(min(e, h)):
                t[rng.randrange(h)] = rng.choice(ALPH)
            out.append((''.join(t), f'near-period-{p}-e{e}'))
    for p in [2, 3]:
        if h % p == 0:
            q = h // p
            base = random_word(q, rng)
            for e in [0, 2, 8]:
                out.append((near_power_word(base, p, rng, e), f'near-{p}th-power-e{e}'))
    for x in [max(1, h // 2), max(1, L - 1)]:
        y = h - x
        if y > 0:
            out.append(('A' * x + 'C' * y, f'two-run-A{x}C{y}'))
            t = list('A' * x + 'C' * y)
            for _ in range(min(5, h)):
                t[rng.randrange(h)] = rng.choice(ALPH)
            out.append((''.join(t), 'two-run-perturbed'))
    for gap in [1, 5, max(1, h // 3)]:
        if gap <= 0 or gap >= h:
            continue
        base = random_word(h, rng)
        t = list(base)
        for i in range(L):
            if rng.random() < 0.92:
                t[(i + gap) % h] = t[i % h]
        out.append((''.join(t), f'low-dmin-gap{gap}'))
    for sshift in [1, max(1, h // 2), h - L]:
        if sshift <= 0 or sshift >= h:
            continue
        base = random_word(h, rng)
        t = list(base)
        for i in range(h):
            if rng.random() < 0.9:
                t[(i + sshift) % h] = t[i]
        out.append((''.join(t), f'low-D-shift{sshift}'))
    return out


def reproduce_unlisted_candidate():
    """Reproduce the exact unlisted candidate from m2-band-census-506.md."""
    rng = random.Random(50625129)
    params = [(400, [420]), (456, [480])]
    for L, hs in params:
        for h in hs:
            cands = generate_candidates(L, h, rng, n_random=2)
            seen = set()
            for s, kind in cands:
                if len(s) != h:
                    continue
                key = canonical_rotation(s)
                if key in seen:
                    continue
                seen.add(key)
                if kind == 'near-period-3-e4' and L == 456 and h == 480:
                    return s, kind, L, h
    raise RuntimeError('unlisted candidate not reproduced')


# --- tau_W / tau_N (from census/map formulas) ---

def least_delta(L: int, ell: int) -> int:
    a, bq = 7859, 90000
    def good(D: int) -> bool:
        return 3 * bq * D * D >= 2 * ell * (3 * a * L + bq * D)
    r = ell / 3.0 + math.sqrt(ell * ell / 9.0 + 2.0 * ell * (a / bq) * L)
    D = max(1, int(r) - 2)
    while D > 1 and good(D - 1):
        D -= 1
    while not good(D):
        D += 1
    return D


def tau_N(L: int, mcoef: int = 51) -> int:
    H = 2 * L
    m = mcoef * (4608 * L * L).bit_length()
    M = H * m
    ell = -((-7 * (192 * M * M).bit_length()) // 10)
    D = least_delta(L, ell)
    return -((-450 * D) // 196)


def tau_W(L: int) -> int:
    m1 = 7 * bitlen(384 * L * L)
    M = 2 * L * m1
    ell = -((-7 * bitlen(192 * M * M)) // 10)

    def good(D: int) -> bool:
        return 270000 * D * D >= 2 * ell * (3 * 7859 * L + 90000 * D)

    a2, b1, c0 = 270000, 180000 * ell, 2 * 3 * 7859 * ell * L
    D = max(1, (b1 + math.isqrt(b1 * b1 + 4 * a2 * c0)) // (2 * a2) - 2)
    while D > 1 and good(D - 1):
        D -= 1
    while not good(D):
        D += 1
    return -((-450 * D) // 196)


# --- exact dmin / pair distances (C-accelerated) ---

def _compile_hamming_helper():
    src = r'''
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int main(int argc, char **argv){
    /* args: mode L h s
       mode dmin: prints min_d
       mode gap:  prints min_d max_d in_gap count
       mode hnp:  prints W1 transitive num_classes max_class max_deg gap_count
    */
    if(argc < 5) return 2;
    const char *mode=argv[1];
    int L=atoi(argv[2]); int h=atoi(argv[3]); const char *S=argv[4];
    if((int)strlen(S)!=h) return 3;
    char (*W)[1025] = malloc((size_t)h * 1025);
    if(!W) return 4;
    for(int i=0;i<h;i++){
        for(int j=0;j<L;j++) W[i][j]=S[(i+j)%h];
        W[i][L]=0;
    }
    if(strcmp(mode,"dmin")==0){
        int min_d=L+1;
        for(int i=0;i<h;i++){
            for(int j=i+1;j<h;j++){
                int d=0; for(int k=0;k<L;k++) if(W[i][k]!=W[j][k]) d++;
                if(d<min_d) min_d=d;
            }
        }
        printf("%d\n",min_d);
        free(W); return 0;
    }
    if(strcmp(mode,"hnp")==0){
        /* args: mode L h s tauN */
        if(argc < 6){ free(W); return 2; }
        int tauN=atoi(argv[5]);
        int gap_lo=2*tauN, gap_hi=3*tauN;
        /* W1: distinct (L-1)-windows */
        /* build (L-1)-windows as strings and check uniqueness via sort */
        char (*Wm1)[1025] = malloc((size_t)h * 1025);
        if(!Wm1){ free(W); return 4; }
        for(int i=0;i<h;i++){
            int Lm=L-1;
            for(int j=0;j<Lm;j++) Wm1[i][j]=S[(i+j)%h];
            Wm1[i][Lm]=0;
        }
        /* simple O(h^2) uniqueness check for small h */
        int w1_unique=1;
        for(int i=0;i<h && w1_unique;i++){
            for(int j=i+1;j<h;j++){
                if(memcmp(Wm1[i],Wm1[j],(size_t)(L-1))==0){ w1_unique=0; break; }
            }
        }
        free(Wm1);
        unsigned char (*adj) = malloc((size_t)h*(size_t)h);
        if(!adj){ free(W); return 4; }
        memset(adj,0,(size_t)h*(size_t)h);
        int gap_count=0; int min_d=L+1; int max_d=0;
        for(int i=0;i<h;i++){
            for(int j=i+1;j<h;j++){
                int d=0; for(int k=0;k<L;k++) if(W[i][k]!=W[j][k]) d++;
                if(d<min_d) min_d=d;
                if(d>max_d) max_d=d;
                if(d>=gap_lo && d<gap_hi) gap_count++;
                if(d < gap_lo){ adj[i*h+j]=1; adj[j*h+i]=1; }
            }
        }
        int trans_ok=1;
        for(int i=0;i<h && trans_ok;i++){
            for(int j=i+1;j<h && trans_ok;j++){
                for(int k=j+1;k<h && trans_ok;k++){
                    int aij=adj[i*h+j], aik=adj[i*h+k], ajk=adj[j*h+k];
                    if(aij && ajk && !aik) trans_ok=0;
                    if(aij && aik && !ajk) trans_ok=0;
                    if(aik && ajk && !aij) trans_ok=0;
                }
            }
        }
        int *seen = malloc((size_t)h*sizeof(int));
        int *stack = malloc((size_t)h*sizeof(int));
        if(!seen||!stack){ free(adj); free(W); return 4; }
        for(int i=0;i<h;i++) seen[i]=0;
        int num_classes=0,max_class=0,max_deg=0;
        for(int i=0;i<h;i++){
            int deg=0; for(int j=0;j<h;j++) if(adj[i*h+j]) deg++;
            if(deg>max_deg) max_deg=deg;
        }
        for(int i=0;i<h;i++){
            if(seen[i]) continue;
            int top=0; stack[top++]=i; seen[i]=1; int sz=0;
            while(top>0){ int v=stack[--top]; sz++; for(int j=0;j<h;j++) if(!seen[j] && adj[v*h+j]){seen[j]=1; stack[top++]=j;} }
            if(sz>max_class) max_class=sz;
            num_classes++;
        }
        printf("w1_unique=%d min_d=%d max_d=%d gap_count=%d transitive=%d num_classes=%d max_class=%d max_deg=%d\n",
               w1_unique,min_d,max_d,gap_count,trans_ok,num_classes,max_class,max_deg);
        free(seen); free(stack); free(adj); free(W); return 0;
    }
    free(W); return 5;
}
'''
    tdir = '/tmp/opencode' if os.path.isdir('/tmp/opencode') else tempfile.gettempdir()
    tmp = os.path.join(tdir, 'verify506_unlisted_helper')
    cpath = tmp + '.c'
    if not os.path.exists(tmp):
        with open(cpath, 'w') as f:
            f.write(src)
        r = subprocess.run(['cc', '-O2', '-o', tmp, cpath], capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError('C helper compile failed: ' + r.stderr[:500])
    return tmp


def run_helper(mode: str, s: str, L: int, *extra: str) -> str:
    helper = _compile_hamming_helper()
    cmd = [helper, mode, str(L), str(len(s)), s] + list(extra)
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f'helper failed: {r.returncode} {r.stderr[:300]}')
    return r.stdout.strip()


def exact_dmin(s: str, L: int) -> int:
    # small C helper for feasibility
    out = run_helper('dmin', s, L)
    return int(out.strip())


# --- Real H_MR test (Theorem MR home class) ---

def real_h_mr_test(s: str, L: int) -> dict:
    """Faithful H_MR home-class test per almost-constant-proposer-506.md.

    H_MR(L): L < |S| < 2L and
      (H1) S has a letter of strictly largest count;
      (H2) exact anchor rule B(S) gives Q1 and CLOSE(S,Q1) returns S
           (as rotation); or B(S) gives nothing, F contains at least one
           marker of S, and CLOSE(S,Q) returns S for every marker Q in F.
    Also band_j = {h : H_j < h <= (4/3)H_j} ∩ (L,2L), H_j=(4/3)^j*L.

    This function evaluates H1 directly. H2 requires the full exact anchor/
    closure procedure; we report it as not-run when H1 fails (H1 is necessary).
    """
    h = len(s)
    in_band = (L < h < 2 * L)
    H_j = [((4/3)**j) * L for j in range(3)]
    band_j = None
    for j in range(3):
        lo = H_j[j]
        hi = (4/3) * H_j[j]
        if lo < h <= hi and L < h < 2 * L:
            band_j = j
            break
    cnt = Counter(s)
    counts_sorted = cnt.most_common()
    top_letter, top_count = counts_sorted[0]
    second_count = counts_sorted[1][1] if len(counts_sorted) > 1 else 0
    h1 = top_count > second_count
    result = {
        'in_band': in_band,
        'band_j': band_j,
        'counts': dict(cnt),
        'top_letter': top_letter,
        'top_count': top_count,
        'second_count': second_count,
        'H1_strict_majority': h1,
        'H2_evaluated': False,
        'H2': None,
        'in_H_MR': False,
    }
    if not in_band or not h1:
        # H1 is necessary for H_MR; no need to run CLOSE.
        result['H2_note'] = 'not evaluated because H1 failed or out of band (H1 is necessary)'
        return result
    # H1 holds: would need full exact anchor rule B(S) + CLOSE(S,Q1).
    # We do not claim H2 here without running it.
    result['H2_note'] = 'H1 holds but full exact CLOSE/anchor not evaluated in this finite packet'
    result['in_H_MR'] = None  # undecided by this check
    return result


def _compile_gem_helper():
    src = r'''
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int idx(char c){
    switch(c){case 'A': return 0; case 'C': return 1; case 'G': return 2; case 'T': return 3;}
    return -1;
}
static char inv(int i){ return "ACGT"[i]; }
int main(int argc, char **argv){
    /* args: L h s */
    if(argc < 4) return 2;
    int L=atoi(argv[1]); int h=atoi(argv[2]); const char *S=argv[3];
    if((int)strlen(S)!=h) return 3;
    int s_max = (9*L)/10;
    /* 1-point */
    int cnt1[4]={0,0,0,0};
    for(int i=0;i<h;i++){ int v=idx(S[i]); if(v>=0) cnt1[v]++; }
    for(int a=0;a<4;a++){
        if(cnt1[a]==1){
            /* find position */
            for(int i=0;i<h;i++) if(idx(S[i])==a){ printf("UNIQUE r=1 d0=0 a0=%c pos=%d s_max=%d\n",inv(a),i,s_max); return 0; }
        }
    }
    /* 2-point: for each d, count all letter pairs */
    for(int d=1; d<=s_max; d++){
        int cnt2[16]; memset(cnt2,0,sizeof(cnt2));
        int pos2[16];
        for(int x=0;x<h;x++){
            int a=idx(S[x]); int b=idx(S[(x+d)%h]);
            if(a<0||b<0) continue;
            int code=a*4+b;
            if(cnt2[code]==0) pos2[code]=x;
            cnt2[code]++;
        }
        for(int code=0;code<16;code++){
            if(cnt2[code]==1){
                printf("UNIQUE r=2 d0=0 d1=%d a0=%c a1=%c pos=%d s_max=%d\n", d, inv(code/4), inv(code%4), pos2[code], s_max);
                return 0;
            }
        }
    }
    /* 3-point */
    for(int d1=1; d1<=s_max; d1++){
        for(int d2=d1+1; d2<=s_max; d2++){
            int cnt3[64]; memset(cnt3,0,sizeof(cnt3));
            int pos3[64];
            for(int x=0;x<h;x++){
                int a=idx(S[x]); int b=idx(S[(x+d1)%h]); int c=idx(S[(x+d2)%h]);
                if(a<0||b<0||c<0) continue;
                int code=a*16+b*4+c;
                if(cnt3[code]==0) pos3[code]=x;
                cnt3[code]++;
            }
            for(int code=0;code<64;code++){
                if(cnt3[code]==1){
                    printf("UNIQUE r=3 d0=0 d1=%d d2=%d a0=%c a1=%c a2=%c pos=%d s_max=%d\n", d1,d2,inv(code/16),inv((code/4)%4),inv(code%4), pos3[code], s_max);
                    return 0;
                }
            }
        }
    }
    printf("NONE s_max=%d\n", s_max);
    return 0;
}
'''
    tdir = '/tmp/opencode' if os.path.isdir('/tmp/opencode') else tempfile.gettempdir()
    tmp = os.path.join(tdir, 'verify506_unlisted_gem')
    cpath = tmp + '.c'
    if not os.path.exists(tmp):
        with open(cpath, 'w') as f:
            f.write(src)
        r = subprocess.run(['cc', '-O2', '-o', tmp, cpath], capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError('GEM C helper compile failed: ' + r.stderr[:500])
    return tmp


def real_gem_test(s: str, L: int) -> dict:
    """Faithful H_GEM test per gap-elimination-markers-506.md.

    Family P: all labelled patterns on r<=3 distinct offsets
    0=d_1<...<d_r<=s_max, r>=1, s_max=floor(9L/10).
    Home class condition (marker hypothesis): some P in this family occurs
    exactly once around S.
    """
    h = len(s)
    in_band_regime = (L < h < 4 * L / 3)  # GEM note regime
    s_max = (9 * L) // 10
    helper = _compile_gem_helper()
    cmd = [helper, str(L), str(h), s]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f'GEM helper failed: {r.returncode} {r.stderr[:300]}')
    out = r.stdout.strip()
    has_unique = out.startswith('UNIQUE')
    return {
        'in_GEM_regime_L_lt_h_lt_4L3': in_band_regime,
        's_max': s_max,
        'unique_marker_found': has_unique,
        'witness': out,
        'in_H_GEM_real': has_unique,  # marker hypothesis satisfied
    }


# --- Real NPOW / NPOW0 tests ---

def real_h_np_test(s: str, L: int, P: int = 16) -> dict:
    """Faithful H_NP(L,P) test per near-power-proposer-506.md Theorem NP.

    Home class H_NP(L,P): L < |S| < 2L and
      (L) L >= 456
      (W1) cyclic (L-1)-windows of S are pairwise distinct
      (G) no window pair has Hamming distance in [2*tau_N(L), 3*tau_N(L))
      (T) relation Hamming(W_x,W_y) < 2*tau_N(L) is transitive
      (P) each window has at most P-1 other windows at distance below 2*tau_N(L)

    Also reports NPOW0 applicability (NPOW0 is h=L only).
    """
    h = len(s)
    tN = tau_N(L)
    out = run_helper('hnp', s, L, str(tN))
    # parse
    parts = dict(kv.split('=') for kv in out.split())
    w1 = parts['w1_unique'] == '1'
    min_d = int(parts['min_d'])
    max_d = int(parts['max_d'])
    gap_count = int(parts['gap_count'])
    transitive = parts['transitive'] == '1'
    num_classes = int(parts['num_classes'])
    max_class = int(parts['max_class'])
    max_deg = int(parts['max_deg'])
    cond_L = L >= 456
    cond_band = (L < h < 2 * L)
    cond_W1 = w1
    cond_G = (gap_count == 0)
    cond_T = transitive
    cond_P = (max_deg <= P - 1)
    in_h_np = cond_L and cond_band and cond_W1 and cond_G and cond_T and cond_P
    # NPOW0 is h==L only (near-power-proposer-506.md Theorem NP0)
    npow0_applicable = (h == L)
    return {
        'L': L, 'h': h, 'P': P,
        'tau_N': tN,
        '2*tau_N': 2 * tN,
        '3*tau_N': 3 * tN,
        'cond_L_L>=456': cond_L,
        'cond_band': cond_band,
        'cond_W1_distinct_Lm1_windows': cond_W1,
        'cond_G_no_pair_in_gap_[2tauN,3tauN)': cond_G,
        'cond_T_transitive_under_2tauN': cond_T,
        'cond_P_max_degree_<=P-1': cond_P,
        'min_d': min_d,
        'max_d': max_d,
        'gap_count_[2tauN,3tauN)': gap_count,
        'num_classes_under_2tauN': num_classes,
        'max_class_size': max_class,
        'max_degree_under_2tauN': max_deg,
        'in_H_NP_real': in_h_np,
        'NPOW0_h_eq_L_applicable': npow0_applicable,
        'NPOW0_note': 'NPOW0 (Theorem NP0) is defined for h==L only; this candidate has h!=L, so NPOW0 is not applicable. The relevant near-power branch is NPOW (H_NP).',
    }


def real_npow0_test(s: str, L: int) -> dict:
    """Faithful NPOW0 applicability/criterion note.

    NPOW0 (Theorem NP0, near-power-proposer-506.md): home class H_NP0 is
    defined at h==L. Therefore for a band candidate (h>L) NPOW0 does not apply.
    """
    h = len(s)
    applicable = (h == L)
    return {
        'h': h, 'L': L,
        'applicable': applicable,
        'in_H_NP0': False if not applicable else None,
        'reason': 'NPOW0 is h==L only (map v2 row 40 / Theorem NP0); candidate has h!=L' if not applicable else 'h==L but criterion not evaluated in this packet',
    }


def c506_singleton_fibre_check(s: str, L: int) -> dict:
    """Separate C_506 singleton-fibre membership check.

    C_506(L) (scope lock / map convention): primitive circular singleton
    own-length L-spectrum fibre truths of unknown length h>=L>=2.

    This check certifies membership by:
      - primitivity
      - h >= L >= 2
      - W1: all cyclic (L-1)-windows are pairwise distinct
      - de Bruijn cycle argument: distinct (L-1)-windows force the L-window
        overlap graph to be a single directed cycle of length h, so the
        own-length L-spectrum determines the word up to rotation (singleton
        fibre). Equivalently no other length-h circular word has the same
        L-window multiset.

    This is a sufficient certificate, not an exhaustive search over all
    length-h circular words (which is infeasible for h=480).
    """
    h = len(s)
    primitive = is_primitive(s)
    length_ok = (h >= L >= 2)
    # W1
    Wm1 = [window_at(s, i, L - 1) for i in range(h)]
    w1_distinct = len(set(Wm1)) == h
    # L-windows distinct (implied by W1, but check directly)
    W = [window_at(s, i, L) for i in range(h)]
    l_windows_distinct = len(set(W)) == h
    # de Bruijn successor is a single h-cycle
    # map each (L-1)-window to its index
    idx = {w: i for i, w in enumerate(Wm1)}
    # successor of position i is the position whose (L-1)-prefix equals suffix of L-window i
    succ = []
    ok_succ = True
    for i in range(h):
        lw = W[i]
        suf = lw[1:]  # length L-1
        j = idx.get(suf)
        if j is None:
            ok_succ = False
            succ.append(None)
        else:
            succ.append(j)
    # check it's a single cycle of length h
    single_cycle = False
    if ok_succ and all(j is not None for j in succ):
        seen = [False] * h
        cur = 0
        order = []
        for _ in range(h):
            if seen[cur]:
                break
            seen[cur] = True
            order.append(cur)
            cur = succ[cur]
        single_cycle = (len(order) == h and cur == 0)
    # W1 implies L-window distinctness
    w1_implies_lw_distinct = True  # logical fact; sanity check
    if w1_distinct and not l_windows_distinct:
        w1_implies_lw_distinct = False
    certified_member = primitive and length_ok and w1_distinct and ok_succ and single_cycle
    return {
        'primitive': primitive,
        'length_ok_h_ge_L_ge_2': length_ok,
        'W1_distinct_Lm1_windows': w1_distinct,
        'L_windows_distinct': l_windows_distinct,
        'debruijn_successor_well_defined': ok_succ,
        'debruijn_single_cycle': single_cycle,
        'w1_implies_Lwindows_distinct_sanity': w1_implies_lw_distinct,
        'singleton_fibre_certified': certified_member,
        'certificate': 'W1 + de Bruijn cycle => own-length L-spectrum singleton fibre (sufficient certificate; no exhaustive fibre search)',
        'member_status': 'MEMBER (certified by W1/de Bruijn singleton-fibre argument)' if certified_member else 'UNDECIDED_OR_NONMEMBER_BY_THIS_CHECK',
    }


def report(s: str, kind: str, L: int, h: int) -> dict:
    dmin = exact_dmin(s, L)
    tw = tau_W(L)
    tN = tau_N(L)
    mr = real_h_mr_test(s, L)
    gem = real_gem_test(s, L)
    np = real_h_np_test(s, L, P=16)
    np0 = real_npow0_test(s, L)
    c506 = c506_singleton_fibre_check(s, L)
    return {
        'candidate': {'kind': kind, 'L': L, 'h': h, 'dmin': dmin, 'tau_W': tw, 'tau_N': tN},
        'H_MR_real': mr,
        'H_GEM_real': gem,
        'H_NP_real_NPOW': np,
        'H_NP0_NPOW0': np0,
        'C_506_membership': c506,
    }


def print_report(r: dict) -> None:
    c = r['candidate']
    print(f"candidate kind={c['kind']} L={c['L']} h={c['h']} dmin={c['dmin']} tau_W={c['tau_W']} tau_N={c['tau_N']}")
    mr = r['H_MR_real']
    print(f"H_MR real: in_H_MR={mr['in_H_MR']}  H1_strict_majority={mr['H1_strict_majority']}  top={mr['top_letter']}:{mr['top_count']} second={mr['second_count']}  band_j={mr['band_j']}")
    print(f"  counts={mr['counts']}")
    print(f"  H2_note={mr.get('H2_note')}")
    gem = r['H_GEM_real']
    print(f"H_GEM real: in_H_GEM={gem['in_H_GEM_real']}  in_regime_L<h<4L/3={gem['in_GEM_regime_L_lt_h_lt_4L3']}  s_max={gem['s_max']}")
    print(f"  witness={gem['witness']}")
    np = r['H_NP_real_NPOW']
    print(f"H_NP (NPOW) real P=16: in_H_NP={np['in_H_NP_real']}")
    print(f"  L>=456={np['cond_L_L>=456']} band={np['cond_band']} W1={np['cond_W1_distinct_Lm1_windows']} G(no gap pair)={np['cond_G_no_pair_in_gap_[2tauN,3tauN)']} T(transitive)={np['cond_T_transitive_under_2tauN']} P(deg<=15)={np['cond_P_max_degree_<=P-1']}")
    print(f"  min_d={np['min_d']} max_d={np['max_d']} gap_count={np['gap_count_[2tauN,3tauN)']} classes={np['num_classes_under_2tauN']} max_class={np['max_class_size']} max_deg={np['max_degree_under_2tauN']}")
    np0 = r['H_NP0_NPOW0']
    print(f"NPOW0 (H_NP0) real: applicable={np0['applicable']} in_H_NP0={np0['in_H_NP0']}")
    print(f"  note={np0['reason']}")
    c506 = r['C_506_membership']
    print(f"C_506 singleton-fibre membership: {c506['member_status']}")
    print(f"  primitive={c506['primitive']} W1={c506['W1_distinct_Lm1_windows']} debruijn_cycle={c506['debruijn_single_cycle']} L_windows_distinct={c506['L_windows_distinct']}")
    print(f"  certificate={c506['certificate']}")


def mutate() -> None:
    s, kind, L, h = reproduce_unlisted_candidate()
    r = report(s, kind, L, h)
    # baseline expectations
    assert r['candidate']['dmin'] == 2
    assert r['H_MR_real']['H1_strict_majority'] is False
    assert r['H_MR_real']['in_H_MR'] is False
    assert r['H_GEM_real']['in_H_GEM_real'] is True
    assert r['H_NP_real_NPOW']['in_H_NP_real'] is False
    assert r['H_NP_real_NPOW']['cond_P_max_degree_<=P-1'] is False
    assert r['H_NP_real_NPOW']['cond_G_no_pair_in_gap_[2tauN,3tauN)'] is True
    assert r['H_NP_real_NPOW']['cond_T_transitive_under_2tauN'] is True
    assert r['H_NP_real_NPOW']['cond_W1_distinct_Lm1_windows'] is True
    assert r['H_NP0_NPOW0']['applicable'] is False
    assert r['C_506_membership']['singleton_fibre_certified'] is True

    # mutation 1: break primitivity/W1-like structure? make non-primitive
    s2 = ('ACGT' * (h // 4))
    assert len(s2) == h
    c2 = c506_singleton_fibre_check(s2, L)
    assert c2['primitive'] is False
    assert c2['singleton_fibre_certified'] is False

    # mutation 2: force H1 to hold by making one letter strictly largest
    s3 = 'A' * (h - 1) + 'C'
    mr3 = real_h_mr_test(s3, L)
    assert mr3['H1_strict_majority'] is True
    assert mr3['in_H_MR'] is None  # undecided because H2 not evaluated

    # mutation 3: break GEM uniqueness by making constant word (no unique marker)
    s4 = 'A' * h
    gem4 = real_gem_test(s4, L)
    assert gem4['in_H_GEM_real'] is False

    # mutation 4: break W1 by creating duplicate (L-1)-windows (constant word)
    c4 = c506_singleton_fibre_check(s4, L)
    assert c4['W1_distinct_Lm1_windows'] is False
    assert c4['singleton_fibre_certified'] is False

    # mutation 5: NPOW0 applicability when h==L
    s5 = s[:L]
    np0_5 = real_npow0_test(s5, L)
    assert np0_5['applicable'] is True

    # mutation 6: a genuine H_NP member? construct a separated window case
    # Use a constant word except one position is not enough (dmin small) - not needed.
    # Instead check that a random-like word with large dmin passes G/P/T vacuously? not guaranteed.
    # So just check the helper runs and returns booleans.
    assert isinstance(r['H_NP_real_NPOW']['in_H_NP_real'], bool)

    print('MUTATION CHECKS PASSED')


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    s, kind, L, h = reproduce_unlisted_candidate()
    r = report(s, kind, L, h)
    print_report(r)
    if args.mutate:
        mutate()
    print('OK')


if __name__ == '__main__':
    main()
