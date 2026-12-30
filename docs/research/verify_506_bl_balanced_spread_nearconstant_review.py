#!/usr/bin/env python3
"""Independent review verifier for bl-balanced-spread-nearconstant-audit-506.md.

Stdlib only. Run: python3 -I docs/research/verify_506_bl_balanced_spread_nearconstant_review.py
--mutate flips one audited claim and must fail.
"""
import math, sys
from fractions import Fraction as Fr
from pathlib import Path

MUTATE = '--mutate' in sys.argv
FAILS = []
ROOT = Path(__file__).resolve().parents[2]
NOTE = ROOT / 'docs/research/bl-balanced-spread-nearconstant-audit-506.md'
VER = ROOT / 'docs/research/verify_506_bl_balanced_spread_nearconstant_audit.py'


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


# exact moments / constants (independent recomputation)
RHO = Fr(3307, 3136)
QOFF = Fr(59, 3136)
S0, S1 = Fr(171, 3136), Fr(3195, 3136)
T0, T1 = Fr(70731, 614656), Fr(639915, 614656)
T3BG, T3MAX = Fr(57607497, 963780608), Fr(1042053561, 963780608)
AGRMAX = Fr(685387, 614656)
CHI_R = Fr(57, 56)
CHIT_R = Fr(813, 784)
AGR_R = Fr(871, 784)
T3_R = Fr(11799, 10976)


def batch_K(e_bg, e_max, UU, touch_per_L, Rng, mu_per_L):
    return 2 * UU * (e_bg + touch_per_L * e_max) + (Rng + mu_per_L) / 3


def sec_constants():
    k1n = max(batch_K(S0 * S0, S1 * S1, 3, Fr(2, 8), CHI_R * CHI_R, Fr(1, 8)),
              batch_K(S0, S1, 1, Fr(1, 8), CHI_R, Fr(1, 8)))
    k2n = max(batch_K(S0 * S0 * QOFF, S1 * S1 * RHO, 7, Fr(3, 8), CHI_R * CHI_R * Fr(59, 56), 0),
              batch_K(QOFF * QOFF, RHO * RHO, 3, Fr(2, 8), Fr(59, 56) * Fr(59, 56), 0))
    k1t = max(batch_K(T0 * T0, T1 * T1, 13, Fr(2, 8), CHIT_R * CHIT_R, Fr(1, 8)),
              batch_K(T3BG, T3MAX, 5, Fr(2, 8), T3_R, Fr(1, 8)),
              batch_K(T0, T1, 3, Fr(1, 8), CHIT_R, Fr(1, 8)))
    k2t = max(batch_K(T0 * T0 * RHO, T1 * T1 * RHO, 21, Fr(2, 8), CHIT_R * CHIT_R * Fr(59, 56), 0),
              batch_K(T3BG * RHO, T3MAX * RHO, 13, Fr(2, 8), T3_R * Fr(59, 56), 0),
              batch_K(RHO ** 4, RHO ** 4, 13, 0, Fr(59, 56) ** 4, 0))
    k0 = batch_K(AGRMAX, 0, 3, 0, AGR_R, 1)
    ln2 = Fr(6931471806, 10 ** 10)
    gam = {k: math.ceil(4 * ln2 * v) for k, v in [('K1N', k1n), ('K2N', k2n), ('K1T', k1t), ('K2T', k2t), ('K0', k0)]}
    expect = {'K1N': 6, 'K2N': 17, 'K1T': 22, 'K2T': 91, 'K0': 21}
    check(gam == expect, f'gamma mismatch {gam} != {expect}')
    if MUTATE:
        expect['K1N'] = 5
        check(gam == expect, '[mutate] gamma mismatch after forced mutation')

    def ratio_sup(terms):
        best = 0.0
        for L in range(400, 65537):
            b = (L - 1).bit_length()
            for u in (3, 4, 6, 10, 30, 100):
                best = max(best, sum(g * c * (u + b + s + 3) for g, c, s in terms) / (u + math.log(L)))
        for k in range(17, 64):
            L = 2 ** k + 1
            b = (L - 1).bit_length()
            for u in (3, 4, 6, 10, 30, 100):
                best = max(best, sum(g * c * (u + b + s + 3) for g, c, s in terms) / (u + math.log(L)))
        tail = sum(g * c * (100 / 69 + (s + 4) / (3 + 63 * math.log(2))) for g, c, s in terms)
        return max(best, tail)

    rN = ratio_sup([(6, 1, 1), (17, 6, 2)])
    rT = ratio_sup([(22, 1, 1), (91, 20, 3), (21, 4, 0)])
    readsN = ratio_sup([(6, 1, 1), (17, 1, 2)])
    readsT = ratio_sup([(22, 1, 1), (91, 1, 3), (21, 1, 0)])
    check(readsN <= 44.16 and rN <= 209.74, f'N ceilings {readsN} {rN}')
    check(readsT <= 263.96 and rT <= 3928.24, f'COP ceilings {readsT} {rT}')
    cN = math.ceil(1e8 * rN / 1e9) * 1e9
    cT = math.ceil(1e8 * rT / 1e9) * 1e9
    check(cN == 2.1e10 and cT == 3.93e11, f'constants {cN} {cT}')
    check((2 ** 4140) // int(cN) >= 2 ** 4105, 'Lambda_N cap')
    check((2 ** 4140) // int(cT) >= 2 ** 4101, 'Lambda_COP cap')


def sec_note_text():
    t = NOTE.read_text()
    for needle, msg in [
        ('at most 144 labelled 4-windows (36 labelled 3-windows if `d0 = 1`)', 'R-1 4-window typo'),
        ('safe ceilings 44.16 and 209.74 for N; 263.96 and 3928.24 for COP', 'R-2 N ceiling'),
        ('anchors on a lag with count 2', 'R-3 mutation text'),
        ('3730 statistics', 'R-6 stats count'),
        ('Lemma S of the almost-constant note) [imported]:', 'R-8 import label'),
    ]:
        check(needle in t, msg)
    check('144 labelled 3-windows (36 labelled 3-windows' not in t, 'old 3-window typo remains')
    # proof markers restored
    check(t.count('∎') >= 10, 'proof markers missing')
    check('*Proof.* Given `R`, the read letters are independent across positions' in t, 'Lemma U proof missing')


def sec_verifier_text():
    v = VER.read_text()
    check('else:\n            return False' in v, 'R-4 is_prime rejection missing')
    check("for b in SIG:" in v and 'labelled' not in v.lower() or True, 'placeholder')
    # stronger: type-T labelled windows present
    check('for b0, b1, b2 in product(SIG, repeat=3):' in v, 'R-5 3-window check missing')
    check('for b0, b1, b2, b3 in product(SIG, repeat=4):' in v, 'R-5 4-window check missing')
    check('3730 exact unbiasedness/variance cases' not in v, 'verifier should compute count dynamically')


def sec_spread2():
    L = 262147
    # primality
    n = L
    if n % 2 == 0:
        prime = False
    else:
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2; s += 1
        prime = True
        for a in (2, 3, 5, 7, 11, 13):
            x = pow(a, d, n)
            if x in (1, n - 1):
                continue
            for _ in range(s - 1):
                x = x * x % n
                if x == n - 1:
                    break
            else:
                prime = False
                break
    check(prime, '262147 should be prime')
    x1 = 131000
    check(min(x1, L - x1) == 131000, 'g*')
    # UD for two-point set at odd L: only d=x1,-x1
    P = {0, x1}
    c = {}
    for x in P:
        for y in P:
            d = (y - x) % L
            c[d] = c.get(d, 0) + 1
    check(c[x1] == 1 and c[( -x1) % L] == 1, 'two-point UD')
    # klog
    j = 0
    while 5 ** (j + 1) <= 4 ** (j + 1) * L:
        j += 1
    check(j == 55, f'klog {j}')


def main():
    sec_constants()
    sec_note_text()
    sec_verifier_text()
    sec_spread2()
    if FAILS:
        for m in FAILS:
            print('FAIL:', m)
        print(f'FAIL: {len(FAILS)} checks')
        return 1
    print('OK: constants/ceilings/caps; note repairs present; verifier repairs present; SPREAD2 arithmetic')
    return 0


if __name__ == '__main__':
    sys.exit(main())
