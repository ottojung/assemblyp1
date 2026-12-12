/* Exact primitive-necklace census (U2) for docs/research/hlist-gaps-506.md.
 * FKM/Duval generation of necklaces over {A,C,G,T}, primitive filter,
 * R1 = at most one non-loop out-edge per vertex of the k_s-de Bruijn
 * multigraph (k_s = min(9,L)), loop iff source 8-mer equals target.
 * Columns: L total R1 sing nosing one nrs u2.
 * cc -O2 verify_506_hlist_gaps_census.c -o census && ./census 16
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL 16
static int L, a[MAXL + 2];
static long long total, c_r1, c_sing, c_nosing, c_one, c_nrs, c_u2;
static int vcnt[1 << 16], vstamp[1 << 16], stamp, touched[64], ntouched;
static void classify(void){
    int b[MAXL + 2];
    for (int i = 0; i < L; i++) b[i] = a[i + 1];
    int cnt[4] = {0,0,0,0};
    for (int i = 0; i < L; i++) cnt[b[i]]++;
    int sing = 0, one = 0;
    for (int b = 0; b < 4; b++) if (cnt[b] == 1) { sing = 1; one++; }
    int k = L < 9 ? L : 9;
    int nv = 1 << (2 * (k - 1));
    stamp++; ntouched = 0;
    int ok = 1;
    for (int i = 0; i < L && ok; i++) {
        int src = 0;
        for (int j = 1; j < k; j++) src = (src << 2) | b[(i - j + L) % L];
        /* src is the (k-1)-mer ending just before position i, in cyclic order */
        int tgt = ((src << 2) & (nv - 1)) | b[i];
        if (src == tgt) continue;              /* loop edge */
        if (vstamp[src] != stamp) { vstamp[src] = stamp; vcnt[src] = 0; touched[ntouched++] = src; }
        if (++vcnt[src] > 1) ok = 0;
    }
    total++;
    if (ok) c_r1++;
    if (sing) c_sing++; else c_nosing++;
    if (one == 1) c_one++;
    if (!ok && sing) c_nrs++;
    if (!ok && !sing) c_u2++;
}
static void gen(int t, int p){
    if (t > L) {
        if (L % p == 0 && p == L) {   /* primitive necklace */
            classify();
        }
        return;
    }
    a[t] = a[t - p];
    gen(t + 1, p);
    for (int j = a[t - p] + 1; j < 4; j++) { a[t] = j; gen(t + 1, t); }
}
int main(int argc, char **argv){
    L = argc > 1 ? atoi(argv[1]) : 14;
    if (L < 2 || L > MAXL) { printf("L out of range\n"); return 2; }
    total = c_r1 = c_sing = c_nosing = c_one = c_nrs = c_u2 = 0;
    a[0] = 0; gen(1, 1);
    printf("%d %lld %lld %lld %lld %lld %lld %lld\n", L, total, c_r1, c_sing, c_nosing, c_one, c_nrs, c_u2);
    return 0;
}
