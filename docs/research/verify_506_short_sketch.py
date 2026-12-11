"""Check finite likelihood projections and adaptive reference bookkeeping."""

from collections import defaultdict
from cmath import exp
from fractions import Fraction
from itertools import product
from math import isclose, isqrt, log, pi, prod


def verify_sketches(length, sketches):
    """Compare direct latent-shift weights with their projected expansion."""
    spacings = range(1, (length + 1) // 2)
    truth_weights = [defaultdict(int) for _ in sketches]
    base_weights = [defaultdict(int) for _ in sketches]
    linear_terms = [defaultdict(int) for _ in sketches]
    lag_terms = [defaultdict(int) for _ in sketches]
    payload_scale = length * 57**2
    for read in product(range(4), repeat=length):
        base = prod(57 if letter == 0 else 1 for letter in read)
        centered = [(-56, 3192, 0, 0)[letter] for letter in read]
        projected = [
            sum(centered[i] * centered[(i + spacing) % length] for i in range(length))
            for spacing in spacings
        ]
        direct = [
            sum(
                prod(
                    57 if letter == (i in (shift, (shift + spacing) % length)) else 1
                    for i, letter in enumerate(read)
                )
                for shift in range(length)
            )
            for spacing in spacings
        ]
        for index, sketch in enumerate(sketches):
            output = sketch(read)
            base_weights[index][output] += base
            linear_terms[index][output] += base * 2 * 57 * sum(centered)
            for lag, (direct_weight, projection) in enumerate(zip(direct, projected)):
                truth_weights[index][output, lag] += direct_weight
                lag_terms[index][output, lag] += base * projection

    laws = []
    for base, linear, lags, truth in zip(base_weights, linear_terms, lag_terms, truth_weights):
        marginals = [{} for _ in spacings]
        reference = {output: Fraction(weight, 60**length) for output, weight in base.items()}
        energy = Fraction(0)
        for output, weight in base.items():
            projected = [
                Fraction(lags[output, lag], weight * 57**2) for lag in range(len(spacings))
            ]
            center = sum(projected) / len(spacings)
            variational_energy = sum((value - center) ** 2 for value in projected)
            energy += reference[output] * variational_energy
            assert sum((a - b) ** 2 for a in projected for b in projected) == (
                2 * len(spacings) * variational_energy
            )
            for lag, marginal in enumerate(marginals):
                assert truth[output, lag] * 57**2 == (
                    payload_scale * weight + linear[output] + lags[output, lag]
                )
                assert truth[output, lag] * 57**2 >= length * weight
                marginal[output] = Fraction(truth[output, lag], length * 60**length)
        for marginal in marginals:
            assert sum(marginal.values()) == 1
        for lag in range(len(spacings)):
            assert sum(lags[output, lag] for output in base) == 0
        bound = 57**2 * energy / (len(spacings) * length**2)
        mean = average(marginals)
        assert sum(chi_square(mean, law) for law in marginals) <= len(spacings) * bound
        assert sum(chi_square(left, right) for left in marginals for right in marginals) <= (
            2 * len(spacings) ** 2 * bound
        )
        laws.append(marginals)
    return laws


def kl(left, right):
    return sum(float(weight) * log(weight / right[key]) for key, weight in left.items())


def chi_square(left, right):
    return sum((weight - right[key]) ** 2 / right[key] for key, weight in left.items())


def average(laws):
    return {key: sum(law[key] for law in laws) / len(laws) for key in laws[0]}


def verify_adaptive_chain(laws):
    """Select a different second sketch based on the first message."""
    first, second_zero, second_one = laws
    second = {0: second_zero, 1: second_one}
    first_ref = average(first)
    second_ref = {message: average(branch) for message, branch in second.items()}
    joint_ref = {
        (message, output): probability * conditional
        for message, probability in first_ref.items()
        for output, conditional in second_ref[message].items()
    }
    fixed_spacing_joints = []
    for lag, law in enumerate(first):
        joint = {
            (message, output): probability * conditional
            for message, probability in law.items()
            for output, conditional in second[message][lag].items()
        }
        fixed_spacing_joints.append(joint)
        chained = kl(first_ref, law) + sum(
            float(probability) * kl(second_ref[message], second[message][lag])
            for message, probability in first_ref.items()
        )
        assert isclose(kl(joint_ref, joint), chained, abs_tol=1e-12)
    assert joint_ref != average(fixed_spacing_joints)


def verify_clipped_lag_margin(length):
    """Check exact orthogonality and the one-bit separation after truncation."""
    spacings = range(1, (length + 1) // 2)
    variance_scaled = Fraction(45472, 855) * 57**2
    cap = 64 * variance_scaled * (isqrt(length) + 1)
    covariance = defaultdict(int)
    clipped_covariance = defaultdict(int)
    for symbols in product((0, 1, 2), repeat=length):
        weight = prod((57, 1, 2)[symbol] for symbol in symbols)
        centered = [(-56, 3192, 0)[symbol] for symbol in symbols]
        scores = [
            sum(centered[i] * centered[(i + spacing) % length] for i in range(length))
            for spacing in spacings
        ]
        for j, score in enumerate(scores):
            clipped = min(cap, max(-cap, score))
            for d, other in enumerate(scores):
                covariance[j, d] += weight * score * other
                clipped_covariance[j, d] += weight * clipped * other
    diagonal = 60**length * length * variance_scaled**2
    for j in range(len(spacings)):
        for d in range(len(spacings)):
            assert covariance[j, d] == (diagonal if j == d else 0)
            if j != d:
                assert clipped_covariance[j, j] - clipped_covariance[j, d] >= diagonal / 2


def verify_conditional_parseval(length):
    """Reconstruct the projected lag vector from conditional Fourier powers."""
    roots = [exp(2j * pi * i / length) for i in range(length)]
    weight_by_message = defaultdict(int)
    power_by_message = defaultdict(float)
    lag_by_message = defaultdict(float)
    variance = float(Fraction(45472, 855))
    for symbols in product((0, 1, 2), repeat=length):
        message = sum((i + 1) * (letter == 1) for i, letter in enumerate(symbols)) % 3
        weight = prod((57, 1, 2)[symbol] for symbol in symbols)
        centered = [(-56 / 57, 56, 0)[symbol] for symbol in symbols]
        weight_by_message[message] += weight
        for k in range(length):
            power = abs(sum(value * roots[(i * k) % length] for i, value in enumerate(centered))) ** 2
            power_by_message[message, k] += weight * (power / length - variance)
            lag = sum(value * centered[(i + k) % length] for i, value in enumerate(centered))
            lag_by_message[message, k] += weight * (lag - (length * variance if k == 0 else 0))
    for message, weight in weight_by_message.items():
        powers = [power_by_message[message, k] / weight for k in range(length)]
        lags = [lag_by_message[message, d] / weight for d in range(length)]
        for d, lag in enumerate(lags):
            reconstructed = sum(value * roots[(k * d) % length] for k, value in enumerate(powers))
            assert abs(reconstructed - lag) <= 1e-8
        assert isclose(sum(value**2 for value in lags), length * sum(value**2 for value in powers))


def main():
    sketches = (
        lambda read: int(read[0] == read[1] == 1),
        lambda read: ((read[0] == read[2] == 1), read[3] == 2),
        lambda read: sum((i + 1) * (letter == 1) for i, letter in enumerate(read)) % 3,
    )
    for length in (5, 6, 7, 9):
        laws = verify_sketches(length, sketches)
        verify_adaptive_chain(laws)
        verify_clipped_lag_margin(length)
        verify_conditional_parseval(length)
    print("Verified projections, adaptive KL, clipping, and conditional Parseval at L=5, 6, 7, 9")


if __name__ == "__main__":
    main()
