# Second small-y implementation for ranks k=2,3; partial plane counts only.
from field import Field
from cubes import seeds
from collections import defaultdict, Counter

def flat(D,depth,base=()):
    if depth==0:
        yield base; return
    for i in sorted(D):
        if i >= 1<<(9-depth): break
        for x in D[i]:
            B={}
            for j in D:
                if j.bit_length()>i.bit_length() and j^i in D and j<(j^i):
                    T={z for z in D[j] if z^x in D[j^i]}
                    if T: B[j]=T
            if len(B)>=(1<<(depth-1))-1: yield from flat(B,depth-1,base+((i,x),))

def check():
    f=Field(13);q=f.q
    S={f.power(x+q,3) for x in range(q)}
    L={f.mul(x%q,f.exp[-f.log[x//q]]) for x in S if x//q}
    assert L==f.slopes[0]
    rows={y:{f.mul(y,s) for s in L} for y in range(1,256)}
    counts=Counter()
    for t in seeds(f,13):
        u=t&~1
        A={}; C=defaultdict(dict); planes=Counter()
        for y,R in rows.items():
            X={x for x in R if x%2==0 and x<(x^u) and x^1 in R and x^u in R and x^u^1 in R}
            if y<128 and X: A[y]=X
            P=defaultdict(set)
            for x in X:
                for z in X:
                    if x<z: P[x^z].add(x)
            for d,H in P.items():
                C[d][y]=H
                for l in H:
                    for h in H:
                        if l<h and d<(l^h): planes[tuple(sorted((d,l^h,d^l^h)))]+=1
        counts['peak']=max(counts['peak'],max(planes.values(),default=0))
        # k=2, rank 4 in seven bits; k=3, rank 4 in eight bits.
        assert not next(flat(A,4),None)
        for D in C.values():
            if len(D)>=15:
                counts['tests']+=1
                assert not next(flat(D,4),None)
        counts['seeds']+=1
    print(counts)
if __name__=='__main__': check()
