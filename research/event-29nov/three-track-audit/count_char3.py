"""Count admissible ordered (x,d) by the kernel of F3^4 -> F3^t."""
from itertools import product
from math import prod
from collections import Counter

vectors = tuple(product(range(3), repeat=4))
zero = (0, 0, 0, 0)

def translate(v, a, w):
    return tuple((x + a*y)%3 for x, y in zip(v,w))

u, v, du, dv = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
conditions = {du, dv, translate(dv,-1,du)}
marks = [(translate(u,r,du),translate(v,r,dv)) for r in range(3)]
for x, y in marks:
    conditions.update((x, y, translate(y,-1,x)))
    for z, w in marks:
        conditions.add(translate(translate(x,1,w),-1,z))

small = frozenset({zero})
known, todo = {small}, [small]
while todo:
    kernel = todo.pop()
    for w in vectors:
        if w in kernel:
            continue
        extension = frozenset(translate(v,a,w) for v in kernel for a in range(3))
        if extension not in known:
            known.add(extension)
            todo.append(extension)
weights = Counter(4 - {1:0,3:1,9:2,27:3,81:4}[len(k)] for k in known if k.isdisjoint(conditions))
print('kernel dimensions by quotient dimension',sorted(weights.items()))
for t in (2,4,6):
    q = 3**t
    pairs = sum(count*prod(q-3**i for i in range(r)) for r, count in weights.items())
    assert pairs%6 == 0
    print(t, pairs, pairs//6)
