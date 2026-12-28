#!/usr/bin/env python3
"""Finite checks for noisy1-20-singleton-fibre-506.md (#506 M2 finite verifier).

Repairs R-SF-1..R-SF-5 from the 2026-12-28 audit:
  - uses correct per-base probabilities (match 19/20, specific wrong 1/60);
  - models the uniform-start mixture P(r|X) = (1/L) sum_j P(r|X,j) explicitly;
  - checks fixed-alignment and uniform-start identities against actual
    likelihoods (no vacuous checks).

Run from the repository root:
    python3 -I docs/research/verify_1-20-singleton-fibre.py
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import log

EPS = Fraction(1, 20)
P_MATCH = Fraction(19, 20)
P_WRONG = Fraction(1, 60)  # (1/20)/3
LOG57 = log(57.0)
# Fixed-alignment per-differing-position KL: D_{1/20}
D_DIFF = float(P_MATCH) * log(float(P_MATCH) / float(P_WRONG)) + float(P_WRONG) * log(
    float(P_WRONG) / float(P_MATCH)
)
D_DIFF_CLOSED = (56.0 / 60.0) * LOG57


def is_primitive(w: str) -> bool:
    L = len(w)
    return all(w != w[s:] + w[:s] for s in range(1, L))


def canon(w: str) -> str:
    return min(w[i:] + w[:i] for i in range(len(w)))


def rot(w: str, j: int) -> str:
    return w[j:] + w[:j]


def hamming(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def p_read_given_start_frac(read: str, genome: str, j: int) -> Fraction:
    g = rot(genome, j)
    prob = Fraction(1, 1)
    for r, x in zip(read, g):
        prob *= P_MATCH if r == x else P_WRONG
    return prob


def p_read_mixture_frac(read: str, genome: str) -> Fraction:
    L = len(genome)
    return sum((p_read_given_start_frac(read, genome, j) for j in range(L)), Fraction(0, 1)) / Fraction(L, 1)


def all_reads(L: int):
    return ["".join(t) for t in product("ACGT", repeat=L)]


def primitive_reps(L: int):
    reps = []
    seen = set()
    for t in product("ACGT", repeat=L):
        w = "".join(t)
        if not is_primitive(w):
            continue
        c = canon(w)
        if c in seen:
            continue
        seen.add(c)
        reps.append(c)
    return reps


def check_model_constants(checks: list[str]) -> None:
    assert P_MATCH == 1 - EPS
    assert P_WRONG == EPS / 3
    assert P_MATCH + 3 * P_WRONG == 1
    assert abs(D_DIFF - D_DIFF_CLOSED) < 1e-15
    assert D_DIFF > 0
    checks.append("model-constants")


def check_audit_counterexample(checks: list[str]) -> None:
    # R-SF from audit: L=2, S=AC, T=AG, r=AC
    S, T, r = "AC", "AG", "AC"
    L = 2
    ps = p_read_mixture_frac(r, S)
    pt = p_read_mixture_frac(r, T)
    assert ps == Fraction(65, 144)
    assert pt == Fraction(29, 3600)
    lr = log(float(ps)) - log(float(pt))
    assert abs(lr - 4.025967264777364) < 1e-9
    # fixed-alignment start 0
    ps0 = p_read_given_start_frac(r, S, 0)
    pt0 = p_read_given_start_frac(r, T, 0)
    assert ps0 == Fraction(19, 20) * Fraction(19, 20)
    assert pt0 == Fraction(19, 20) * Fraction(1, 60)
    assert abs((log(float(ps0)) - log(float(pt0))) - LOG57) < 1e-15
    # fixed-alignment expected KL for d_H=1
    d = hamming(S, T)
    assert d == 1
    assert abs(d * D_DIFF - D_DIFF_CLOSED) < 1e-15
    assert abs(d * D_DIFF - 3.77351451664558) < 1e-9
    # the old wrong formula gives negative value
    wrong = d * log(19.0 / 20.0) + (L - d) * log(1.0 / 20.0)
    assert wrong < -3.0
    assert abs(lr - wrong) > 7.0
    checks.append("audit-counterexample")


def check_rotation_invariance(checks: list[str]) -> None:
    # P(r|rot^k(X)) = P(r|X) because the start mixture is over all starts.
    for L in [2, 3, 4]:
        reads = all_reads(L)
        for S in primitive_reps(L)[:5]:  # small deterministic sample
            base = [p_read_mixture_frac(r, S) for r in reads]
            for k in range(1, L):
                Sk = rot(S, k)
                for idx, r in enumerate(reads):
                    assert p_read_mixture_frac(r, Sk) == base[idx]
        checks.append(f"rotation-invariance-L{L}")


def check_pair_fixed_frac(S: str, T: str, reads: list[str], checks: list[str]) -> None:
    L = len(S)
    for j in range(L):
        Sj = rot(S, j)
        Tj = rot(T, j)
        d = hamming(Sj, Tj)
        e = 0.0
        total = Fraction(0, 1)
        for r in reads:
            pr_s = p_read_given_start_frac(r, S, j)
            pr_t = p_read_given_start_frac(r, T, j)
            total += pr_s
            a = sum(1 for ri, si, ti in zip(r, Sj, Tj) if ri == si and ri != ti)
            b = sum(1 for ri, si, ti in zip(r, Sj, Tj) if ri == ti and ri != si)
            assert 0 <= a <= d
            assert 0 <= b <= d
            assert a + b <= d
            ratio = Fraction(pr_s, pr_t)
            expected_ratio = Fraction(57, 1) ** (a - b)
            assert ratio == expected_ratio, (S, T, j, r, ratio, expected_ratio)
            # expectation uses actual log-likelihood ratio (not the algebraic shortcut)
            e += float(pr_s) * (log(float(pr_s)) - log(float(pr_t)))
        assert total == 1
        assert abs(e - d * D_DIFF) < 1e-12, (S, T, j, d, e, d * D_DIFF)
    checks.append(f"fixed-L{L}")


def check_pair_mixture_frac(S: str, T: str, reads: list[str], checks: list[str]) -> None:
    L = len(S)
    total_s = Fraction(0, 1)
    total_t = Fraction(0, 1)
    kl = 0.0
    for r in reads:
        ps = p_read_mixture_frac(r, S)
        pt = p_read_mixture_frac(r, T)
        assert ps > 0
        assert pt > 0
        total_s += ps
        total_t += pt
        kl += float(ps) * (log(float(ps)) - log(float(pt)))
    assert total_s == 1
    assert total_t == 1
    assert kl >= -1e-12, (S, T, kl)
    assert kl > 1e-9, (S, T, kl)
    checks.append(f"mixture-L{L}")


def check_pair_fixed_float(S: str, T: str, reads: list[str], S_tab, T_tab, checks: list[str]) -> None:
    L = len(S)
    S_rots, S_by_start, _ = S_tab
    T_rots, T_by_start, _ = T_tab
    for j in range(L):
        Sj = S_rots[j]
        Tj = T_rots[j]
        d = hamming(Sj, Tj)
        e = 0.0
        total = 0.0
        for idx, r in enumerate(reads):
            pr_s = S_by_start[j][idx]
            pr_t = T_by_start[j][idx]
            total += pr_s
            a = 0
            b = 0
            for ri, si, ti in zip(r, Sj, Tj):
                if ri == si and ri != ti:
                    a += 1
                elif ri == ti and ri != si:
                    b += 1
            assert 0 <= a <= d
            assert 0 <= b <= d
            assert a + b <= d
            # exact ratio identity in exponent form: pr_s/pr_t == 57^(a-b)
            ratio = pr_s / pr_t
            expected_ratio = 57.0 ** (a - b)
            assert abs(ratio - expected_ratio) / max(expected_ratio, 1e-300) < 1e-12, (S, T, j, r, ratio, expected_ratio)
            e += pr_s * ((a - b) * LOG57)
        assert abs(total - 1.0) < 1e-12
        assert abs(e - d * D_DIFF) < 1e-10, (S, T, j, d, e, d * D_DIFF)
    checks.append(f"fixed-L{L}")


def check_pair_mixture_float(S: str, T: str, reads: list[str], S_tab, T_tab, checks: list[str]) -> None:
    L = len(S)
    _, _, S_mix = S_tab
    _, _, T_mix = T_tab
    total_s = 0.0
    total_t = 0.0
    kl = 0.0
    for idx, _r in enumerate(reads):
        ps = S_mix[idx]
        pt = T_mix[idx]
        assert ps > 0
        assert pt > 0
        total_s += ps
        total_t += pt
        kl += ps * (log(ps) - log(pt))
    assert abs(total_s - 1.0) < 1e-12
    assert abs(total_t - 1.0) < 1e-12
    assert kl >= -1e-12, (S, T, kl)
    assert kl > 1e-9, (S, T, kl)
    checks.append(f"mixture-L{L}")


L5_C_SOURCE = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <assert.h>

static const double PM = 19.0/20.0;
static const double PW = 1.0/60.0;
static const double LOG57 = 4.04305126783455; /* log(57) */

static int is_primitive(const char *w, int L) {
    for (int s = 1; s < L; s++) {
        int ok = 1;
        for (int i = 0; i < L; i++) if (w[i] != w[(i+s)%L]) { ok = 0; break; }
        if (ok) return 0;
    }
    return 1;
}
static void canon(const char *w, int L, char *out) {
    for (int i = 0; i < L; i++) out[i] = w[i];
    out[L] = 0;
    char tmp[16];
    for (int s = 1; s < L; s++) {
        for (int i = 0; i < L; i++) tmp[i] = w[(i+s)%L];
        tmp[L] = 0;
        if (strcmp(tmp, out) < 0) strcpy(out, tmp);
    }
}
static int hamming(const char *a, const char *b, int L) {
    int d=0; for(int i=0;i<L;i++) if(a[i]!=b[i]) d++; return d;
}
static double p_start(const char *read, const char *genome, int L, int j) {
    double p = 1.0;
    for (int i = 0; i < L; i++) {
        char g = genome[(j+i)%L];
        p *= (read[i] == g) ? PM : PW;
    }
    return p;
}
int main(void) {
    int L = 5;
    int nreads = 1;
    for (int i=0;i<L;i++) nreads *= 4;
    char reads[1024][6];
    for (int r=0;r<nreads;r++) {
        int x=r;
        for (int i=L-1;i>=0;i--) { int v=x%4; reads[r][i] = "ACGT"[v]; x/=4; }
        reads[r][L]=0;
    }
    char reps[512][6];
    int nreps=0;
    char w[6], c[6];
    int total_words=1; for(int i=0;i<L;i++) total_words*=4;
    for (int idx=0; idx<total_words; idx++) {
        int x=idx;
        for (int i=L-1;i>=0;i--) { int v=x%4; w[i]="ACGT"[v]; x/=4; }
        w[L]=0;
        if (!is_primitive(w,L)) continue;
        canon(w,L,c);
        int seen=0; for(int i=0;i<nreps;i++) if(strcmp(reps[i],c)==0) {seen=1; break;}
        if(!seen) { strcpy(reps[nreps++], c); }
    }
    double (*mix)[1024] = malloc(sizeof(double)*nreps*1024);
    assert(mix);
    for (int i=0;i<nreps;i++) {
        double sum=0.0;
        for (int r=0;r<nreads;r++) {
            double s=0.0;
            for (int j=0;j<L;j++) s += p_start(reads[r], reps[i], L, j);
            mix[i][r] = s / L;
            sum += mix[i][r];
        }
        assert(fabs(sum - 1.0) < 1e-12);
    }
    long pair_count=0;
    long fixed_checks=0;
    long mix_checks=0;
    for (int i=0;i<nreps;i++) {
        for (int k=i+1;k<nreps;k++) {
            for (int j=0;j<L;j++) {
                char Sj[6], Tk[6];
                for(int p=0;p<L;p++){ Sj[p]=reps[i][(j+p)%L]; Tk[p]=reps[k][(j+p)%L]; }
                Sj[L]=0; Tk[L]=0;
                int d = hamming(Sj,Tk,L);
                double e = 0.0;
                double total=0.0;
                for (int r=0;r<nreads;r++) {
                    double ps = p_start(reads[r], reps[i], L, j);
                    double pt = p_start(reads[r], reps[k], L, j);
                    total += ps;
                    int a=0,bm=0;
                    for(int p=0;p<L;p++){
                        if(reads[r][p]==Sj[p] && reads[r][p]!=Tk[p]) a++;
                        else if(reads[r][p]==Tk[p] && reads[r][p]!=Sj[p]) bm++;
                    }
                    assert(a>=0 && a<=d);
                    assert(bm>=0 && bm<=d);
                    assert(a+bm<=d);
                    double ratio = ps/pt;
                    double expected = pow(57.0, (double)(a-bm));
                    double denom = expected; if (denom < 1e-300) denom = 1e-300;
                    assert(fabs(ratio-expected)/denom < 1e-9);
                    /* expectation uses actual log-likelihood ratio */
                    e += ps * (log(ps) - log(pt));
                    fixed_checks++;
                }
                assert(fabs(total-1.0) < 1e-12);
                double d_diff = (56.0/60.0) * 4.04305126783455; /* D_{1/20} */
                assert(fabs(e - d * d_diff) < 1e-9);
            }
            double total_s=0.0,total_t=0.0,kl=0.0;
            for(int r=0;r<nreads;r++){
                double ps=mix[i][r], pt=mix[k][r];
                assert(ps>0 && pt>0);
                total_s+=ps; total_t+=pt;
                kl += ps * (log(ps)-log(pt));
            }
            assert(fabs(total_s-1.0) < 1e-12);
            assert(fabs(total_t-1.0) < 1e-12);
            assert(kl >= -1e-12);
            assert(kl > 1e-9);
            mix_checks++;
            pair_count++;
        }
    }
    printf("OK: L=5 reps=%d pairs=%ld fixed_checks=%ld mix_checks=%ld\n", nreps, pair_count, fixed_checks, mix_checks);
    free(mix);
    return 0;
}
'''


def check_l5_via_c(checks: list[str]) -> None:
    import os, subprocess, tempfile
    cc = os.environ.get("CC", "cc")
    tmp = "/tmp/opencode"
    os.makedirs(tmp, exist_ok=True)
    src = os.path.join(tmp, "verify_1_20_l5.c")
    binp = os.path.join(tmp, "verify_1_20_l5")
    with open(src, "w") as f:
        f.write(L5_C_SOURCE)
    subprocess.check_call([cc, "-O2", "-o", binp, src, "-lm"])
    out = subprocess.check_output([binp], text=True).strip()
    assert out.startswith("OK: L=5"), out
    # parse expected counts
    assert "reps=204" in out
    assert "pairs=20706" in out
    assert "fixed_checks=106014720" in out
    assert "mix_checks=20706" in out
    checks.append("L5-c:" + out)


def main() -> None:
    checks: list[str] = []
    check_model_constants(checks)
    check_audit_counterexample(checks)
    check_rotation_invariance(checks)

    for L in [2, 3, 4]:
        reads = all_reads(L)
        reps = primitive_reps(L)
        for S in reps:
            total = sum((p_read_mixture_frac(r, S) for r in reads), Fraction(0, 1))
            assert total == 1
        checks.append(f"sum1-L{L}-n{len(reps)}")

        pair_count = 0
        for i in range(len(reps)):
            for j in range(i + 1, len(reps)):
                S, T = reps[i], reps[j]
                check_pair_fixed_frac(S, T, reads, checks)
                check_pair_mixture_frac(S, T, reads, checks)
                pair_count += 1
        checks.append(f"pairs-L{L}-n{pair_count}")

    # L=5 exhaustive check via compiled C helper (same identities, feasible).
    check_l5_via_c(checks)

    print(f"OK: {len(checks)} checks passed")


if __name__ == "__main__":
    main()
