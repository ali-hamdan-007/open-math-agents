"""Certify restoration for every extra unit class modulo 57."""

from math import gcd, lcm

MODULUS = 57
OLD_CLASSES = (46, 26, 49, 50)
OLD_POPULATIONS = (68, 114, 114, 114)
TARGET = (0, 0, 7)
SQUARE_LOG = {pow(4, exponent, 19): exponent for exponent in range(9)}


def add(left, right):
    return tuple((x + y) % modulus for x, y, modulus in zip(left, right, (9, 2, MODULUS)))


def multiple(value, count):
    return tuple(x * count % modulus for x, modulus in zip(value, (9, 2, MODULUS)))


def atom(residue):
    return (SQUARE_LOG[pow(residue, 2, 19)], 1, pow(residue, -1, MODULUS))


def neutral_block(residue):
    order = next(k for k in range(1, 37) if pow(residue, k, MODULUS) == 1)
    return lcm(order, MODULUS, 2)


def verify():
    reachable = {(0, 0, 0): ()}
    for residue, limit in zip(OLD_CLASSES, OLD_POPULATIONS):
        next_reachable = {}
        for state, counts in reachable.items():
            for count in range(limit + 1):
                new_state = add(state, multiple(atom(residue), count))
                witness = counts + (count,)
                if new_state not in next_reachable or (sum(witness), witness) < (
                    sum(next_reachable[new_state]), next_reachable[new_state]
                ):
                    next_reachable[new_state] = witness
        reachable = next_reachable

    predicted_old = {
        (j, parity, reciprocal)
        for j in (0, 3, 6)
        for parity in (0, 1)
        for reciprocal in range(MODULUS)
        if reciprocal % 3 == j // 3
    }
    assert set(reachable) == predicted_old
    assert TARGET not in reachable

    print("| Extra class | Neutral block | Extra selected | Counts in 46, 26, 49, 50 |")
    print("| ---: | ---: | ---: | :--- |")
    restored = 0
    maxima = [0] * len(OLD_CLASSES)
    total_product = pow(46, 68, MODULUS)
    total_reciprocal = 68 * pow(46, -1, MODULUS)
    assert total_product == 7
    assert total_product * total_reciprocal % MODULUS == 50
    for residue in range(1, MODULUS):
        if gcd(residue, MODULUS) != 1 or residue in OLD_CLASSES:
            continue
        period = neutral_block(residue)
        assert pow(residue, period, MODULUS) == 1
        assert multiple(atom(residue), period) == (0, 0, 0)
        for count in range(1, period + 1):
            needed = add(TARGET, multiple(atom(residue), -count))
            if needed in reachable:
                counts = reachable[needed]
                break
        else:
            raise AssertionError(residue)

        square_log, _, inverse = atom(residue)
        assert period == (342 if square_log % 3 else 114)
        maxima = [max(previous, count) for previous, count in zip(maxima, counts)]
        if square_log % 3:
            predicted_count = 3 * pow(-square_log, -1, 3)
        else:
            predicted_count = pow(inverse - square_log // 3, -1, 3)
        assert count == predicted_count
        assert sum(counts) + count >= 3
        assert sum(OLD_POPULATIONS) + period - sum(counts) - count >= 3

        product = pow(residue, count, MODULUS)
        reciprocal = count * pow(residue, -1, MODULUS)
        for old_residue, old_count in zip(OLD_CLASSES, counts):
            product = product * pow(old_residue, old_count, MODULUS) % MODULUS
            reciprocal += old_count * pow(old_residue, -1, MODULUS)
        other_product = total_product * pow(product, -1, MODULUS) % MODULUS
        assert product**2 % MODULUS == 1
        assert (sum(counts) + count) % 2 == 0
        assert (product * reciprocal - other_product) % MODULUS == 0
        assert (other_product * (total_reciprocal - reciprocal) - product) % MODULUS == 0
        restored += 1
        print(f"| {residue} | {period} | {count} | {counts} |")
    assert restored == 32
    assert maxima == [4, 6, 4, 4]


if __name__ == "__main__":
    verify()
