"""Exact finite checks for the block-sketch likelihood expansion.

Binary channel rows are (8, 4)/12 and (3, 9)/12. The checks enumerate
uniform shifts directly, then project product likelihoods through a
nonlinear stochastic block encoder.
"""

from fractions import Fraction
from itertools import product
from math import prod

ORDINARY = (8, 4)
MARKER = (3, 9)


def row_laws(length):
    lags = range(1, (length + 1) // 2)
    base, statistic, truth = [], [], [[] for _ in lags]
    for row in product(range(2), repeat=length):
        z = [Fraction(MARKER[bit], ORDINARY[bit]) - 1 for bit in row]
        row_weight = prod(ORDINARY[bit] for bit in row)
        base.append(Fraction(row_weight, 12**length))
        values = [sum(z[i] * z[(i + lag) % length] for i in range(length)) for lag in lags]
        statistic.append(values)
        for index, lag in enumerate(lags):
            true_weight = sum(
                prod(
                    (MARKER if i in (start, (start + lag) % length) else ORDINARY)[bit]
                    for i, bit in enumerate(row)
                )
                for start in range(length)
            )
            probability = Fraction(true_weight, length * 12**length)
            assert probability == base[-1] * (1 + (2 * sum(z) + values[index]) / length)
            truth[index].append(probability)

    variance = sum(
        Fraction(p, 12) * (Fraction(q, p) - 1) ** 2
        for p, q in zip(ORDINARY, MARKER)
    )
    for d, true_law in enumerate(truth):
        assert sum(true_law) == 1
        for j in range(len(lags)):
            expected_lag = sum(prob * values[j] for prob, values in zip(true_law, statistic))
            assert expected_lag == (variance**2 if d == j else 0)
            baseline_covariance = sum(
                prob * values[d] * values[j] for prob, values in zip(base, statistic)
            )
            assert baseline_covariance == (length * variance**2 if d == j else 0)

    reference = [sum(weights) / len(lags) for weights in zip(*truth)]
    assert sum(reference) == 1
    return truth, reference


def stochastic_message(block):
    same_first_bits = len({row % 2 for row in block}) == 1
    block_parity = sum(row.bit_count() for row in block) % 2
    return Fraction(3 if same_first_bits and block_parity == 0 else 1, 4)


def check_block(true_law, reference, size):
    delta = [prob / weight - 1 for prob, weight in zip(true_law, reference)]
    assert sum(weight * val for weight, val in zip(reference, delta)) == 0
    second_moment = sum(weight * val**2 for weight, val in zip(reference, delta))

    remainder_energy = Fraction(0)
    linear_remainder_product = Fraction(0)
    messages = [[Fraction(0) for _ in range(4)] for _ in range(2)]
    for block in product(range(len(reference)), repeat=size):
        weight = prod(reference[row] for row in block)
        true_weight = prod(true_law[row] for row in block)
        linear = sum(delta[row] for row in block)
        remainder = true_weight / weight - 1 - linear
        remainder_energy += weight * remainder**2
        linear_remainder_product += weight * linear * remainder
        chance = stochastic_message(block)
        for mass, bucket in zip((chance, 1 - chance), messages):
            bucket[0] += mass * weight
            bucket[1] += mass * true_weight
            bucket[2] += mass * weight * linear
            bucket[3] += mass * weight * remainder

    assert remainder_energy == (1 + second_moment)**size - 1 - size * second_moment
    assert linear_remainder_product == 0
    assert sum(bucket[0] for bucket in messages) == 1
    assert sum(bucket[1] for bucket in messages) == 1
    for reference_mass, true_mass, linear_mass, remainder_mass in messages:
        assert true_mass - reference_mass == linear_mass + remainder_mass

    projected_chi_square = sum(
        (true_mass - reference_mass)**2 / reference_mass
        for reference_mass, true_mass, _, _ in messages
    )
    assert projected_chi_square <= (1 + second_moment)**size - 1
    assert sum(rem**2 / ref for ref, _, _, rem in messages) <= remainder_energy

    reverse_chi_square = sum((truth - ref)**2 / truth for ref, truth, _, _ in messages)
    projected_fourth = sum((truth - ref)**4 / ref**3 for ref, truth, _, _ in messages)
    inverse_second = sum(ref**3 / truth**2 for ref, truth, _, _ in messages)
    raw_inverse_second = sum(
        weight**3 / prob**2 for prob, weight in zip(true_law, reference)
    )**size
    assert inverse_second <= raw_inverse_second
    return reverse_chi_square, projected_fourth, inverse_second


def main():
    for length, sizes in ((5, (1, 2, 3)), (7, (2,)), (9, (1,))):
        truth, reference = row_laws(length)
        for size in sizes:
            moments = [check_block(true_law, reference, size) for true_law in truth]
            reverse_chi_square, projected_fourth, inverse_second = [
                sum(values) / len(truth) for values in zip(*moments)
            ]
            assert reverse_chi_square**2 <= projected_fourth * inverse_second
            print(f"L={length}, k={size}: all {len(truth)} lags passed exact checks")


if __name__ == "__main__":
    main()
