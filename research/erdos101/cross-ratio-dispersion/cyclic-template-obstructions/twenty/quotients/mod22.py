from collections import Counter
from itertools import combinations_with_replacement

N, P, W = 11, 67, 9
assert all(P%d for d in range(2,9))
assert pow(W,N,P) == 1 and W != 1
T = [[pow(W,i*j,P) for j in range(N)] for i in range(N)]
IT = [[pow(N,-1,P) * pow(W,-i*j,P) % P for j in range(N)] for i in range(N)]

def counts(total, length, cap):
    if not length:
        if total == 0:
            yield ()
        return
    for value in range(min(total,cap)+1):
        for rest in counts(total-value,length-1,cap):
            yield (value,) + rest

def transform(a, mat):
    return [sum(x*y for x,y in zip(a,row)) % P for row in mat]

def convolution(a,b):
    return [sum(a[j]*b[(i-j)%N] for j in range(N)) for i in range(N)]

def restricted_sums(a,b):
    n = [(a if t%2 == 0 else b)[t%N] for t in range(22)]
    out = [0]*22
    for i in range(22):
        out[2*i%22] += n[i]*(n[i]-1)//2
        for j in range(i):
            out[(i+j)%22] += n[i]*n[j]
    return out

def representatives():
    return sorted({
        min(tuple(sorted((x*k+c)%N for x in triple))
            for k in range(1,N) for c in range(N))
        for triple in combinations_with_replacement(range(N),3)
    })

def check():
    triples = representatives()
    assert triples == [(0,0,0),(0,0,1),(0,1,2),(0,1,3)]
    minority = list(counts(7,N,4))
    assert len(minority) == len(set(minority)) == 18722
    spectra = [(a,transform(a,T)) for a in minority]
    survivors = []
    for triple in triples:
        projected_cross = [8+triple.count(i) for i in range(N)]
        rhs = transform(projected_cross,T)
        assert all(rhs)
        tally = Counter()
        examples = []
        for a,fa in spectra:
            tally['minority vectors'] += 1
            if not all(fa):
                continue
            tally['nonzero spectrum'] += 1
            b = transform([r*pow(x,-1,P) % P for r,x in zip(rhs,fa)],IT)
            if sum(b)!=13 or max(b)>4:
                continue
            tally['bounded majority'] += 1
            if convolution(a,b) != projected_cross:
                continue
            tally['exact cross'] += 1
            sums = restricted_sums(a,b)
            if min(sums) < 8:
                continue
            tally['even floor'] += 1
            examples.append((a,tuple(b)))
        print(triple, rhs, dict(tally))
        if examples:
            print('  first witness',examples[0])
        survivors.append(examples)
    return survivors

if __name__ == "__main__":
    check()
