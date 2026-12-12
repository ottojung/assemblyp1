/* Exact primitive-necklace census for
 * docs/research/full-read-bl-repairs2-506.md (#506, milestone 2, B = L).
 *
 * Two independent enumerations of primitive DNA necklaces of length L:
 *
 *   ./census fkm L          FKM/Duval necklace generation + minimal-period filter
 *   ./census exhaustive L   all 4^L words + period filter; rotation-invariant
 *                           counts divided by L (a primitive word has L
 *                           distinct rotations)
 *
 * Classification of a primitive word (all properties rotation invariant):
 *   R1   every vertex of the k_s-de Bruijn multigraph, k_s = min(9,L), has at
 *        most one non-loop out-edge counted with multiplicity, where an edge
 *        is a loop iff its source vertex equals its target vertex
 *        (v = e[0..k-2], target v[1..k-2] . e[k-1]).
 *   sing has a letter of multiplicity 1; one  exactly one such letter;
 *   nrs  not R1 and sing;  nosing no such letter;  u2 = not R1 and not sing.
 *
 * Printed columns:
 *   L total R1 sing nosing one nrs u2
 *
 * cc -O2 verify_506_full_read_bl_repairs2_census.c -o census
 * ./census fkm 14
 * ./census exhaustive 14
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXL 16

static int L;
static int w[MAXL];
static long long total, c_r1, c_sing, c_nosing, c_one, c_nrs, c_u2;

static int r1_ok(const int *x, int len)
{
    int k = len < 9 ? len : 9;
    int i, j;
    int src[MAXL], loop[MAXL];
    int tsrc[64], tcnt[64], used[64];
    if (k < 9)
        return 1; /* the graph is a single cycle: out-degree exactly 1 */
    memset(used, 0, sizeof used);
    for (i = 0; i < len; i++) {
        int s = 0, t = 0;
        for (j = 0; j < 8; j++) {
            s = s * 4 + x[(i + j) % len];
            t = t * 4 + x[(i + 1 + j) % len];
        }
        src[i] = s;
        loop[i] = (s == t);
    }
    for (i = 0; i < len; i++) {
        int h;
        if (loop[i])
            continue;
        h = src[i] & 63;
        while (used[h] && tsrc[h] != src[i])
            h = (h + 1) & 63;
        if (!used[h]) {
            used[h] = 1;
            tsrc[h] = src[i];
            tcnt[h] = 1;
        } else if (++tcnt[h] >= 2) {
            return 0; /* two non-loop out-edges at one vertex, with multiplicity */
        }
    }
    return 1;
}

static void classify(const int *x, int len)
{
    int c[4] = {0, 0, 0, 0};
    int i, sing = 0, one = 0, r;
    for (i = 0; i < len; i++)
        c[x[i]]++;
    for (i = 0; i < 4; i++)
        if (c[i] == 1)
            sing = 1;
    for (i = 0; i < 4; i++)
        if (c[i] == 1)
            one++;
    r = r1_ok(x, len);
    total++;
    c_r1 += r;
    c_sing += sing;
    c_nosing += !sing;
    c_one += (one == 1);
    c_nrs += (sing && !r);
    c_u2 += (!sing && !r);
}

static int primitive(const int *x, int len)
{
    int p, i;
    for (p = 1; p < len; p++) {
        if (len % p)
            continue;
        int ok = 1;
        for (i = 0; i < len; i++)
            if (x[i] != x[i % p]) {
                ok = 0;
                break;
            }
        if (ok)
            return 0;
    }
    return 1;
}

/* FKM: a[0..t-1] pre-necklace with period p and a[t-1] < 4 */
static int a[MAXL];
static void gen(int t, int p)
{
    int j;
    if (t == L) {
        if (L % p == 0 && p == L) /* Lyndon word: primitive necklace representative */
            classify(a, L);
        return;
    }
    a[t] = a[t - p];
    gen(t + 1, p);
    for (j = a[t - p] + 1; j < 4; j++) {
        a[t] = j;
        gen(t + 1, t + 1);
    }
}

static void run_fkm(void)
{
    a[0] = 0;
    gen(0, 1);
}

static void run_exhaustive(void)
{
    long long code, n = 1;
    int i;
    for (i = 0; i < L; i++)
        n *= 4;
    for (code = 0; code < n; code++) {
        long long q = code;
        for (i = 0; i < L; i++) {
            w[i] = (int)(q & 3);
            q >>= 2;
        }
        if (!primitive(w, L))
            continue;
        classify(w, L);
    }
    total /= L;
    c_r1 /= L;
    c_sing /= L;
    c_nosing /= L;
    c_one /= L;
    c_nrs /= L;
    c_u2 /= L;
}

int main(int argc, char **argv)
{
    if (argc != 3 || (strcmp(argv[1], "fkm") && strcmp(argv[1], "exhaustive"))) {
        fprintf(stderr, "usage: %s fkm|exhaustive L\n", argv[0]);
        return 2;
    }
    L = atoi(argv[2]);
    if (L < 2 || L > MAXL) {
        fprintf(stderr, "L out of range\n");
        return 2;
    }
    if (!strcmp(argv[1], "fkm"))
        run_fkm();
    else
        run_exhaustive();
    printf("%d %lld %lld %lld %lld %lld %lld %lld\n", L, total, c_r1, c_sing,
           c_nosing, c_one, c_nrs, c_u2);
    return 0;
}
