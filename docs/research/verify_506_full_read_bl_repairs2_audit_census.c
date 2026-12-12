/* Independent exact primitive-necklace census for
 * docs/research/full-read-bl-repairs2-audit-506.md (#506, milestone 2).
 *
 * This is the auditor's own implementation, written from the definitions; it
 * does not import or copy the audited census program.
 *
 *   ./census fkm L        FKM necklace generation, minimal-period filter
 *   ./census exhaustive L all 4^L words, minimal-period filter, counts / L
 *
 * For each primitive rotation class of length L over {A,C,G,T} it classifies
 *   R1    the true R1 of full-read-dispatch-506.md: in the k_s-de Bruijn
 *         multigraph, k_s = min(9,L), every vertex has at most one non-loop
 *         out-edge counted with multiplicity, an edge being a loop iff
 *         source == target (so the 8-mer source equals the 8-mer target);
 *   ship  the audited census helper: discard every exit a equal to v[0],
 *         i.e. every edge whose exit letter equals the leading letter of the
 *         source vertex;
 *   sing  a letter occurs exactly once; one: exactly one such letter;
 *   nosing: no such letter; nrs: not R1 and sing; u2: not R1 and nosing.
 * It prints
 *   L total R1 sing nosing one nrs u2 shipR1 shipU2
 *
 * cc -O2 verify_506_full_read_bl_repairs2_audit_census.c -o census
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXL 16
#define NV 65536 /* 4^8 8-mers, for k_s = 9 */

static int L;
static int a[MAXL + 1];
static int w[MAXL];

static long long total, c_r1, c_sing, c_nosing, c_one, c_nrs, c_u2;
static long long c_ship_r1, c_ship_u2;

/* stamp arrays: each word gets a fresh stamp, so no clearing is needed */
static int cur;
static int st_true[NV], cnt_true[NV];
static int st_ship[NV], cnt_ship[NV];

static int r1_true(const int *x, int len)
{
    int k = len < 9 ? len : 9;
    int i, j;
    if (k < 9)
        return 1; /* one cycle: out-degree exactly 1 at every vertex */
    cur++;
    for (i = 0; i < len; i++) {
        int src = 0, tgt = 0;
        for (j = 0; j < 8; j++)
            src = src * 4 + x[(i + j) % len];
        for (j = 0; j < 8; j++)
            tgt = tgt * 4 + x[(i + 1 + j) % len];
        if (src == tgt)
            continue;
        if (st_true[src] != cur) {
            st_true[src] = cur;
            cnt_true[src] = 1;
        } else if (++cnt_true[src] >= 2) {
            return 0;
        }
    }
    return 1;
}

static int r1_ship(const int *x, int len)
{
    int k = len < 9 ? len : 9;
    int i, j;
    if (k < 9)
        return 1;
    cur++;
    for (i = 0; i < len; i++) {
        int src = 0;
        int lead = x[i]; /* v[0] of the source vertex */
        int exit;
        for (j = 0; j < 8; j++)
            src = src * 4 + x[(i + j) % len];
        exit = x[(i + 8) % len];
        if (exit == lead)
            continue; /* the shipped helper discards this exit */
        if (st_ship[src] != cur) {
            st_ship[src] = cur;
            cnt_ship[src] = 1;
        } else if (++cnt_ship[src] >= 2) {
            return 0;
        }
    }
    return 1;
}

static void classify(void)
{
    int c[4] = {0, 0, 0, 0};
    int i, nsing = 0, r1, ship;
    for (i = 0; i < L; i++)
        c[w[i]]++;
    for (i = 0; i < 4; i++)
        if (c[i] == 1)
            nsing++;
    r1 = r1_true(w, L);
    ship = r1_ship(w, L);
    total++;
    c_r1 += r1;
    c_ship_r1 += ship;
    c_sing += (nsing > 0);
    c_nosing += (nsing == 0);
    c_one += (nsing == 1);
    c_nrs += ((nsing > 0) && !r1);
    c_u2 += ((nsing == 0) && !r1);
    c_ship_u2 += ((nsing == 0) && !ship);
}

static void gen(int t, int p)
{
    if (t > L) {
        if (L % p == 0 && p == L) { /* primitive necklace */
            memcpy(w, a + 1, L * sizeof(int));
            classify();
        }
        return;
    }
    a[t] = a[t - p];
    gen(t + 1, p);
    {
        int j;
        for (j = a[t - p] + 1; j < 4; j++) {
            a[t] = j;
            gen(t + 1, t);
        }
    }
}

static int is_primitive(const int *x, int len)
{
    int d, i;
    for (d = 1; d < len; d++) {
        if (len % d)
            continue;
        for (i = d; i < len; i++)
            if (x[i] != x[i - d])
                break;
        if (i == len)
            return 0;
    }
    return 1;
}

static int counts_are_words; /* set by the exhaustive mode */

static void report(void)
{
    /* the exhaustive mode counts words: each primitive class L times */
    if (counts_are_words && L > 0) {
        total /= L; c_r1 /= L; c_sing /= L; c_nosing /= L; c_one /= L;
        c_nrs /= L; c_u2 /= L; c_ship_r1 /= L; c_ship_u2 /= L;
    }
    printf("%d %lld %lld %lld %lld %lld %lld %lld %lld %lld\n", L, total,
           c_r1, c_sing, c_nosing, c_one, c_nrs, c_u2, c_ship_r1, c_ship_u2);
}

int main(int argc, char **argv)
{
    int mode_exhaustive = 0;
    long long i;
    if (argc != 3) {
        fprintf(stderr, "usage: %s fkm|exhaustive L\n", argv[0]);
        return 2;
    }
    if (!strcmp(argv[1], "exhaustive"))
        mode_exhaustive = 1;
    else if (strcmp(argv[1], "fkm")) {
        fprintf(stderr, "unknown mode\n");
        return 2;
    }
    L = atoi(argv[2]);
    if (L < 1 || L > MAXL) {
        fprintf(stderr, "L out of range\n");
        return 2;
    }
    if (!mode_exhaustive) {
        a[0] = 0;
        gen(1, 1);
    } else {
        long long n = 1;
        counts_are_words = 1;
        int j;
        for (j = 0; j < L; j++)
            n *= 4;
        for (i = 0; i < n; i++) {
            long long v = i;
            for (j = L - 1; j >= 0; j--) {
                w[j] = (int)(v & 3);
                v >>= 2;
            }
            if (is_primitive(w, L))
                classify();
        }
    }
    report();
    return 0;
}
