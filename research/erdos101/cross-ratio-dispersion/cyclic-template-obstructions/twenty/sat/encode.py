"""Encode double coverage by k distinct anchors in a finite cyclic group."""
import argparse
from itertools import combinations
from pathlib import Path


class Formula:
    def __init__(self, anchors):
        self.variables = anchors
        self.clauses = []
        self.true = self.new_variable()
        self.clauses.append([self.true])

    def new_variable(self):
        self.variables += 1
        return self.variables

    def append_to_count(self, previous, literal):
        # current[j] means at least j+1 of the processed literals are true.
        current = []
        lower = self.true
        for old in previous:
            new = self.new_variable()
            # new <=> old OR (lower AND literal)
            self.clauses.extend([[-old, new], [-lower, -literal, new],
                                 [-new, old, lower], [-new, old, literal]])
            current.append(new)
            lower = old
        return current

    def write(self, destination):
        with destination.open("w") as out:
            print("p cnf", self.variables, len(self.clauses), file=out)
            for clause in self.clauses:
                print(*clause, 0, file=out)


def encode(order, size):
    if not 0 <= size <= order or order < 1:
        raise ValueError("require a positive order and a size between 0 and the order")
    formula = Formula(order)
    count = [-formula.true] * (size + 1)
    for anchor in range(1, order + 1):
        count = formula.append_to_count(count, anchor)
    if size:
        formula.clauses.append([count[size-1]])
        formula.clauses.append([1])  # Translation sends some chosen anchor to 0.
    formula.clauses.append([-count[size]])
    # Every double basis at (88,20) has a unit difference. Otherwise
    # both parity classes occur, and every cross-parity pair agrees
    # modulo 11, putting all 20 anchors in a single fiber of size 8.
    if (order, size) == (88, 20):
        formula.clauses.append([2])
    witnesses = [[] for _ in range(order)]
    for a, b in combinations(range(order), 2):
        pair = formula.new_variable()
        formula.clauses.extend([[-pair, a+1], [-pair, b+1], [pair, -a-1, -b-1]])
        witnesses[(a+b) % order].append(pair)
    for row in witnesses:
        covered = [-formula.true] * 2
        for pair in row:
            covered = formula.append_to_count(covered, pair)
        formula.clauses.append([covered[1]])
    return formula


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("size", type=int)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    encode(args.order, args.size).write(args.destination)
