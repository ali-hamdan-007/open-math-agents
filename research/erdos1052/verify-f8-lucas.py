from ast import literal_eval
from math import prod
from pathlib import Path

CERT = Path(__file__).with_name('f8-lucas-cert.txt')
verified = {2}

for line_no, line in enumerate(CERT.read_text().splitlines(), 1):
    if not line.strip():
        continue
    q, witness, factors = literal_eval(line)
    assert all(p in verified for p, _ in factors), (line_no, q, 'unproved dependency')
    assert prod(p ** e for p, e in factors) == q - 1, (line_no, q, 'bad factorization')
    assert pow(witness, q - 1, q) == 1, (line_no, q, 'Fermat failure')
    for p, _ in factors:
        assert pow(witness, (q - 1) // p, q) != 1, (line_no, q, p, 'order failure')
    verified.add(q)

targets = {
    1238926361552897,
    93461639715357977769163558199606896584051237541638188580280321,
    6813678835133,
    6858383112618019943789085627966716441736433191317,
}
assert targets <= verified
print(f'verified {len(verified) - 1} Lucas certificates; all four F8 targets are prime')
