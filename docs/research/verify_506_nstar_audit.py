#!/usr/bin/env python3
"""Independent finite checks for nstar-audit-506.md (issue #506, session 49).

This verifier was written for the audit and imports neither session-49
verifier.  Probabilities that are claimed exact are ``fractions.Fraction``;
the only floating-point operation in a KL value is the logarithm.
Finite checks are evidence for the instances listed: they do not prove
the all-parameter analytic statements, whose proofs are in the audit note.
"""

from __future__ import annotations

import math
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

P_MATCH = Fraction(19, 20)
P_MISS = Fraction(1, 60)
LAMBDA = Fraction(14, 15)
V5 = Fraction(45472, 855)
BETA = Fraction(784, 855)
ALPHA = V5 - BETA  # 784/15


def k_prob(letter: int, observed: int) -> Fraction:
    """Exact 5% symmetric substitution channel K(letter, observed)."""
    return P_MATCH if letter == observed else P_MISS


def z_value(letter: int, observed: int) -> Fraction:
    """K(observed|letter)/K(observed|A) - 1 with A = 0."""
    return k_prob(letter, observed) / k_prob(0, observed) - 1


def windows(word: tuple[int, ...], length: int) -> list[tuple[int, ...]]:
    h = len(word)
    return [tuple(word[(x + i) % h] for i in range(length)) for x in range(h)]


def read_law(word: tuple[int, ...], L: int):
    """Exact read law: uniform mixture over starts, K applied per letter."""
    h = len(word)
    law = defaultdict(Fraction)
    for window, count in Counter(windows(word, L)).items():
        for observed in product(range(4), repeat=L):
            prob = Fraction(1)
            for letter, obs in zip(window, observed):
                prob *= k_prob(letter, obs)
            law[observed] += Fraction(count, h) * prob
    return dict(law)


def kl(p: dict, q: dict) -> float:
    total = 0.0
    for read, mass in p.items():
        other = q.get(read)
        if other is None or other == 0:
            return float("inf")
        total += float(mass) * math.log(float(mass) / float(other))
    return total


def spectrum(word: tuple[int, ...], L: int):
    counts = Counter(windows(word, L))
    return tuple(sorted(counts.items()))


def canon(word: tuple[int, ...]) -> tuple[int, ...]:
    n = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(n))


def primitive(word: tuple[int, ...]) -> bool:
    n = len(word)
    return not any(
        n % d == 0 and all(word[i] == word[i % d] for i in range(n))
        for d in range(1, n)
    )


def placements(counts: dict[int, int], h: int):
    """All words of length h with the given letter counts (by positions)."""
    letters = sorted(counts)
    out: list[tuple[int, ...]] = []

    def rec(idx: int, remaining: tuple[int, ...], chosen: dict[int, tuple[int, ...]]):
        if idx == len(letters):
            word = [None] * h  # type: ignore[list-item]
            for letter, positions in chosen.items():
                for pos in positions:
                    word[pos] = letter
            assert all(v is not None for v in word)
            out.append(tuple(word))  # type: ignore[arg-type]
            return
        letter = letters[idx]
        for positions in combinations(remaining, counts[letter]):
            rest = tuple(p for p in remaining if p not in set(positions))
            chosen[letter] = positions
            rec(idx + 1, rest, chosen)
            del chosen[letter]

    rec(0, tuple(range(h)), {})
    return out


def singleton_by_counts(word: tuple[int, ...], L: int) -> bool:
    """Singleton own-length L-fibre, via the incidence count argument.

    Every position of a length-h circular word lies in exactly L of its
    length-L windows (L <= h), so the spectrum's letter-incidence totals
    force the letter counts of any competitor.  We then enumerate every
    word with those counts and count rotation classes with the spectrum.
    """
    h = len(word)
    assert L <= h
    target = spectrum(word, L)
    totals = Counter()
    for window, count in target:
        for letter in window:
            totals[letter] += count
    counts: dict[int, int] = {}
    for letter in range(4):
        assert totals[letter] % L == 0
        counts[letter] = totals[letter] // L
    assert sum(counts.values()) == h
    classes = set()
    for cand in placements({a: c for a, c in counts.items() if c}, h):
        if spectrum(cand, L) == target:
            classes.add(canon(cand))
    assert canon(word) in classes
    return len(classes) == 1


def check_channel_moments() -> dict[str, Fraction]:
    """Exact one-coordinate moments under the all-A law (A = 0)."""
    pa = [k_prob(0, y) for y in range(4)]

    def moment(letter: int, power: int) -> Fraction:
        return sum(pa[y] * z_value(letter, y) ** power for y in range(4))

    v5 = moment(1, 2)
    beta = sum(pa[y] * z_value(1, y) * z_value(2, y) for y in range(4))
    assert v5 == V5 and beta == BETA and v5 - beta == ALPHA == Fraction(784, 15)
    # Non-A Gram block is alpha*I + beta*J on the three non-A letters:
    # eigenvalues alpha (multiplicity 2) and alpha + 3*beta.
    for a in (1, 2, 3):
        for b in (1, 2, 3):
            gab = sum(pa[y] * z_value(a, y) * z_value(b, y) for y in range(4))
            assert gab == (ALPHA + BETA if a == b else BETA)
    assert ALPHA > V5 / 2  # 52.2666... > 26.5918...
    moments = {
        "mu3": moment(1, 3),
        "mu4": moment(1, 4),
        "mu6": moment(1, 6),
        "e_zb_zc2": sum(pa[y] * z_value(1, y) * z_value(2, y) ** 2 for y in range(4)),
        "e_zb_zc3": sum(pa[y] * z_value(1, y) * z_value(2, y) ** 3 for y in range(4)),
    }
    # Finite integer-vector check of the quadratic form alpha*||x||^2 + beta*(sum x)^2.
    for x in product(range(-3, 4), repeat=3):
        if not any(x):
            continue
        value = ALPHA * sum(v * v for v in x) + BETA * sum(x) ** 2
        assert value >= V5
        if sum(v * v for v in x) == 1:
            assert value == V5
    return moments


def tilted_density(word_letter: int, h: int, L: int, other_letter: int):
    """q_A(1 + S/h) for A^(h-1)<other_letter>, as exact Fractions per read."""
    out: dict[tuple[int, ...], Fraction] = {}
    for read in product(range(4), repeat=L):
        qa = Fraction(1)
        s = Fraction(0)
        for y in read:
            qa *= k_prob(0, y)
            s += z_value(other_letter, y)
        out[read] = qa * (1 + s / h)
    return out


def check_one_defect_identities() -> int:
    checks = 0
    for L in (2, 3):
        for h in (L, L + 1, 2 * L):
            for letter in (1, 2):
                word = tuple([0] * (h - 1) + [letter])
                assert read_law(word, L) == tilted_density(letter, h, L, letter)
                checks += 1
    return checks


def one_c_tilted_kl(L: int, h: int) -> float:
    """Adjacent one-C KL from (n_C, n_A, n_other) counts under q_A.

    Here ``other`` lumps the two letters distinct from A and C, hence
    probability 2/60 per coordinate; the weights must sum to 1.
    """
    total = 0.0
    weight_sum = 0.0
    fact = math.factorial
    for nc in range(L + 1):
        for na in range(L - nc + 1):
            no = L - nc - na
            w = fact(L) / (fact(nc) * fact(na) * fact(no))
            w *= (1 / 60) ** nc * (19 / 20) ** na * (2 / 60) ** no
            weight_sum += w
            s = 56 * nc - (56 / 57) * na
            u, v = s / h, s / (h + 1)
            total += w * (1 + u) * math.log((1 + u) / (1 + v))
    assert abs(weight_sum - 1.0) < 1e-12
    return total


def same_length_tilted_kl(L: int, h: int) -> tuple[float, float]:
    """KL(A^(h-1)B || A^(h-1)C) from (n_A, n_B, n_C, n_D) counts under q_A.

    The fourth category is the single remaining letter D, probability
    1/60.  (The session-49 verifier used 2/60 here; its weights sum to
    (61/60)^L, not 1.  See the audit note, Sec. 4.)
    """
    total = 0.0
    weight_sum = 0.0
    fact = math.factorial
    for nb in range(L + 1):
        for nc in range(L - nb + 1):
            for nd in range(L - nb - nc + 1):
                na = L - nb - nc - nd
                w = fact(L) / (fact(nb) * fact(nc) * fact(nd) * fact(na))
                w *= (19 / 20) ** na * (1 / 60) ** nb * (1 / 60) ** nc * (1 / 60) ** nd
                weight_sum += w
                u = (56 * nb - (56 / 57) * na) / h
                v = (56 * nc - (56 / 57) * na) / h
                total += w * (1 + u) * math.log((1 + u) / (1 + v))
    return total, weight_sum


def check_rates() -> tuple[int, int]:
    n1 = 0
    for L in (2, 3, 4, 5, 10):
        for h in (200 * L, 1000 * L):
            value = one_c_tilted_kl(L, h)
            ratio = value / (L * float(V5) / (2 * h**4))
            if h >= 1000 * L:
                assert 0.9 <= ratio <= 1.1, (L, h, ratio)
            n1 += 1
    n2 = 0
    for L in (2, 3, 4, 5, 10, 20):
        h = 112 * L
        value, wsum = same_length_tilted_kl(L, h)
        assert abs(wsum - 1.0) < 1e-12
        ratio = value / (L * float(ALPHA) / h**2)
        assert 0.7 <= ratio <= 4.0, (L, h, ratio)
        n2 += 1
    for L in (2, 3):
        value, _ = same_length_tilted_kl(L, 1000)
        assert value < 1.0 / 1000  # refutes KL >= c/h for c = 1 at h = 1000
        n2 += 1
    return n1, n2


def pooled_letter_variance(word: tuple[int, ...], L: int, target: int) -> float:
    """Exact variance of one read's observed frequency of ``target``."""
    means = []
    cond_vars = []
    for window in windows(word, L):
        ps = [k_prob(letter, target) for letter in window]
        means.append(sum(ps) / L)
        cond_vars.append(sum(p * (1 - p) for p in ps) / (L * L))
    mean = sum(means) / len(means)
    second = sum(c + m * m for c, m in zip(cond_vars, means)) / len(means)
    return float(second - mean * mean)


def check_prefilter() -> tuple[int, float, float]:
    # Integer step over all 4-letter compositions, B <= 7.
    def compositions(total: int):
        if total == 0:
            yield (0, 0, 0, 0)
            return
        for a in range(total + 1):
            for b in range(total - a + 1):
                for c in range(total - a - b + 1):
                    yield (a, b, c, total - a - b - c)

    checks = 0
    for B in range(2, 8):
        tol = Fraction(1, 50 * B * B)
        all_comp = {h: list(compositions(h)) for h in range(1, B + 1)}
        for h in range(1, B + 1):
            for hp in range(1, B + 1):
                for comp in all_comp[h]:
                    for comp_p in all_comp[hp]:
                        if max(
                            abs(Fraction(comp_p[i], hp) - Fraction(comp[i], h))
                            for i in range(4)
                        ) <= tol:
                            assert all(
                                comp_p[i] * h == comp[i] * hp for i in range(4)
                            )
                            checks += 1
    # Pooled-estimator counterexample to an nL Hoeffding rate:
    # S = A^(5L) C^(5L), h = 10L = B.  Var(frequency per read) = Theta(1),
    # so the pooled standard error at n = B^4/L is >> 1/(100 B^2).
    L = 10
    h = 10 * L
    word = tuple([0] * (5 * L) + [1] * (5 * L))
    var = pooled_letter_variance(word, L, 0)
    n_target = h**4 / L
    ratio = math.sqrt(var / n_target) / (1.0 / (100 * h * h))
    assert var > 0.1 and ratio > 20
    return checks, var, ratio


def kstar(s_word: tuple[int, ...], t_word: tuple[int, ...], L: int) -> int | None:
    m = len(t_word) // len(s_word)
    assert len(t_word) == m * len(s_word)
    for kk in range(1, L + 1):
        cs = {w: Fraction(c, len(s_word)) for w, c in Counter(windows(s_word, kk)).items()}
        ct = {w: Fraction(c, len(t_word)) for w, c in Counter(windows(t_word, kk)).items()}
        if any(cs.get(w, 0) != ct.get(w, 0) for w in set(cs) | set(ct)):
            return kk
    return None


def check_theorem_b_components() -> tuple[int, list[tuple]]:
    # K D K^T = lambda^2 D for basis matrices with zero row/col sums (exact).
    K = [[k_prob(a, y) for y in range(4)] for a in range(4)]
    n_exact = 0
    for a in range(4):
        for ap in range(4):
            if ap == a:
                continue
            for b in range(4):
                for bp in range(4):
                    if bp == b:
                        continue
                    D = [[Fraction(0)] * 4 for _ in range(4)]
                    D[a][b] = D[ap][bp] = Fraction(1)
                    D[a][bp] = D[ap][b] = Fraction(-1)
                    noisy = [
                        [
                            sum(K[i][x] * D[x][y] * K[j][y] for x in range(4) for y in range(4))
                            for j in range(4)
                        ]
                        for i in range(4)
                    ]
                    assert noisy == [
                        [LAMBDA**2 * D[i][j] for j in range(4)] for i in range(4)
                    ]
                    n_exact += 1
    rows = []
    cases = [
        ((0, 0, 1), (0, 0, 0, 1, 0, 1), 3),
        ((0, 0, 0, 1), (0, 0, 0, 0, 1, 0, 0, 1), 4),
        ((0, 0, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2),
    ]
    for s_word, t_word, L in cases:
        assert primitive(s_word) and primitive(t_word)
        # Proportional compositions, checked directly:
        hs, ht = len(s_word), len(t_word)
        assert ht % hs == 0
        m = ht // hs
        cs, ct = Counter(s_word), Counter(t_word)
        assert all(ct[a] == m * cs[a] for a in range(4))
        assert singleton_by_counts(s_word, L) and singleton_by_counts(t_word, L)
        ks = kstar(s_word, t_word, L)
        assert ks is not None
        ls, lt = read_law(s_word, L), read_law(t_word, L)
        value = max(kl(ls, lt), kl(lt, ls))
        bound = 2 * float(LAMBDA) ** (2 * ks) / ht**2
        assert value >= bound
        rows.append((L, ks, value, bound))
    assert rows[1][1] == 4  # the explicit k* = L example at L = 4
    return n_exact, rows


def check_transposition() -> list[tuple[int, int, float, float]]:
    rows = []
    for L, hs in ((2, (16, 64, 256, 1024, 4096)), (3, (16, 64, 256))):
        previous = None
        for h in hs:
            s_word = tuple([0] * (h - 2) + [1, 2])
            t_word = tuple([0] * (h - 2) + [2, 1])
            ls, lt = read_law(s_word, L), read_law(t_word, L)
            fwd, rev = kl(ls, lt), kl(lt, ls)
            value = max(fwd, rev)
            rows.append((L, h, fwd, rev))
            if previous is not None:
                assert value * h < previous
            previous = value * h
    for L, h in ((2, 4), (2, 5), (2, 6), (2, 16)):
        s_word = tuple([0] * (h - 2) + [1, 2])
        t_word = tuple([0] * (h - 2) + [2, 1])
        assert primitive(s_word) and primitive(t_word)
        assert Counter(s_word) == Counter(t_word)
        assert singleton_by_counts(s_word, L) and singleton_by_counts(t_word, L)
    return rows


def check_singleton_refutation_pair() -> int:
    checks = 0
    for L in (2, 3):
        for h in (2 * L, 112 * L):
            for letter in (1, 2):
                word = tuple([0] * (h - 1) + [letter])
                assert primitive(word)
                assert singleton_by_counts(word, L)
                checks += 1
    return checks


def check_corollary_arithmetic() -> tuple[float, float]:
    # 2*lambda^4 is 1.517..., not 1.417... (which equals 2*lambda^5).
    c2 = 2 * LAMBDA**4
    assert float(c2) == float(2 * (14 / 15) ** 4)
    assert abs(float(c2) - 1.5176691358) < 1e-9
    # B-1 repair factor ((B-1)/B)^4 at the smallest allowed B.
    factor = ((2001 - 1) / 2001) ** 4
    assert factor > 0.997
    # Corollary B2 implication on a finite grid (log form, no underflow):
    # L <= 5 + 7.25 ln B (and L <= B) => ln2 + 2L*ln(lambda) + 2 ln B - ln L >= 0.
    log_lam = math.log(14 / 15)
    for B in range(2, 5001):
        max_l = min(B, int(math.floor(5 + 7.25 * math.log(B))))
        for L in range(2, max_l + 1):
            assert math.log(2) + 2 * L * log_lam + 2 * math.log(B) - math.log(L) >= 0
    return float(c2), factor


def main() -> None:
    moments = check_channel_moments()
    n_id = check_one_defect_identities()
    n_adj, n_same = check_rates()
    n_pre, var_pooled, ratio_pooled = check_prefilter()
    n_tensor, rows_b = check_theorem_b_components()
    rows_tr = check_transposition()
    n_sing = check_singleton_refutation_pair()
    c2, factor = check_corollary_arithmetic()
    print(f"channel moments: mu3={float(moments['mu3']):.4f} mu4={float(moments['mu4']):.1f} "
          f"E[ZB ZC^2]={float(moments['e_zb_zc2']):.4f}")
    print(f"one-defect identities={n_id}; adjacent one-C rates={n_adj}; "
          f"same-length rates={n_same} (correct other-letter weight 1/60)")
    print(f"pre-filter integer cases={n_pre}; pooled Var(A-freq/read)={var_pooled:.4f} "
          f"at h=10L, SE/target ratio at n=B^4/L: {ratio_pooled:.1f}")
    print(f"tensor identity basis cases={n_tensor}; k* rows (L,k*,KLmax,bound): "
          + ", ".join(f"({r[0]},{r[1]},{r[2]:.3g},{r[3]:.3g})" for r in rows_b))
    print("transposition (L,h,KLfwd,KLrev): "
          + ", ".join(f"({L},{h},{f:.6g},{r:.6g})" for L, h, f, r in rows_tr))
    print(f"refutation-pair singleton cases={n_sing}; 2*lambda^4={c2:.6f}; "
          f"((B-1)/B)^4 at B=2001: {factor:.6f}")
    print("OK")


if __name__ == "__main__":
    main()
