"""Compare the SAT decision with direct enumeration on small groups."""
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile

from encode import encode

def covers(order, anchors):
    counts = [0] * order
    for a, b in combinations(anchors, 2):
        counts[(a+b) % order] += 1
    return min(counts) >= 2

with tempfile.TemporaryDirectory() as scratch:
    file = Path(scratch) / "test.cnf"
    tested = 0
    for order in range(1, 13):
        for size in range(order + 1):
            expected = any(covers(order, a) for a in combinations(range(order), size))
            encode(order, size).write(file)
            run = subprocess.run([sys.argv[1], "-q", str(file)], capture_output=True, text=True)
            assert run.returncode in (10,20), run.stderr
            assert (run.returncode == 10) == expected, (order,size)
            if expected:
                assignment = {int(v) for line in run.stdout.splitlines() if line.startswith("v ")
                              for v in line[2:].split()}
                anchors = [a for a in range(order) if a+1 in assignment]
                assert len(anchors)==size and covers(order,anchors)
            tested += 1
    print(f"{tested} decisions matched, positive assignments independently counted")
