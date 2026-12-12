/*
 * Exact exhaustive census of binary pair classes (= homometric classes of the
 * minority set) for circular binary words of length L, primitive only.
 *
 * Usage:  cc -O2 verify_506_full_read_bl_pairlist_census.c -o census
 *         ./census 24
 *
 * Output: one line
 *   L=<L> primitive=<number of primitive words> classes=<pair classes>
 *   max=<maximal number of rotation classes in one pair class>
 *
 * Method: enumerate all 2^L binary masks; skip non-primitive words; compute the
 * ordered difference multiset D of the 1-set; hash D; keep the canonical
 * rotation representative and the count per class.  Exact integer arithmetic.
 * This is the program quoted for L=18..24 in
 * full-read-bl-pairlist-506.md (the shipped Python verifier covers L<=16).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int L;

static int primitive_mask(int mask) {
    for (int p = 1; p < L; p++) {
        if (L % p) continue;
        int ok = 1;
        for (int i = 0; i < L && ok; i++)
            if (((mask >> i) & 1) != ((mask >> (i % p)) & 1)) ok = 0;
        if (ok) return 0;
    }
    return 1;
}

static int canon(int mask) {
    int best = mask, full = (1 << L) - 1;
    for (int r = 1; r < L; r++) {
        int m = ((mask << r) | (mask >> (L - r))) & full;
        if (m < best) best = m;
    }
    return best;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    L = atoi(argv[1]);
    if (L < 2 || L > 26) return 2;
    int N = 1 << L;
    int H = 1;
    while (H < 2 * N) H <<= 1;
    int *head = malloc((size_t)H * sizeof(int));
    for (int i = 0; i < H; i++) head[i] = -1;
    int *next = malloc((size_t)N * sizeof(int));
    int *rep = malloc((size_t)N * sizeof(int));
    int *size = malloc((size_t)N * sizeof(int));
    uint64_t *hs = malloc((size_t)N * sizeof(uint64_t));
    uint8_t *store = malloc((size_t)N * (size_t)L);
    if (!head || !next || !rep || !size || !hs || !store) return 3;
    int nsig = 0, d[64];
    long long primitive = 0;
    for (int mask = 0; mask < N; mask++) {
        if (!primitive_mask(mask)) continue;
        primitive++;
        memset(d, 0, sizeof d);
        for (int x = 0; x < L; x++)
            if ((mask >> x) & 1)
                for (int y = 0; y < L; y++)
                    if ((mask >> y) & 1) d[(y - x + L) % L]++;
        uint64_t h = 1469598103934665603ULL;
        for (int i = 0; i < L; i++) {
            h ^= (uint64_t)(d[i] + 1);
            h *= 1099511628211ULL;
        }
        int pos = (int)(h & (uint64_t)(H - 1)), found = -1;
        while (head[pos] != -1) {
            int s = head[pos];
            if (hs[s] == h && memcmp(store + (size_t)s * L, d, (size_t)L) == 0) {
                found = s;
                break;
            }
            pos = (pos + 1) & (H - 1);
        }
        if (found == -1) {
            int s = nsig++;
            hs[s] = h;
            memcpy(store + (size_t)s * L, d, (size_t)L);
            next[s] = head[pos];
            head[pos] = s;
            rep[s] = canon(mask);
            size[s] = 1;
        } else {
            size[found]++;
        }
    }
    int mx = 0;
    for (int s = 0; s < nsig; s++)
        if (size[s] > mx) mx = size[s];
    printf("L=%d primitive=%lld classes=%d max=%d\n", L, primitive, nsig, mx / L);
    return 0;
}
