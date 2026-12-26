from field import Field
from lift import mask,rankcheck,lift

def spaces(S,d):
    if not d:
        yield frozenset([0]); return
    if len(S)<(1<<d)-1: return
    for a in S:
        L={b for b in S if a<b<(a^b) and a^b in S}
        for V in spaces(L,d-1): yield V|{v^a for v in V}

def check(m):
    f=Field(m); q=f.q; Q=q*q
    C={f.power(x,3) for x in range(1,Q)}
    lines={frozenset(f.times(c,i) for i in range(q)) for c in C}
    V=set(spaces(C,m-1)); inside=sum(any(v<=L for L in lines) for v in V)
    print(m,'cubes',len(V),inside)
    assert (len(V),inside)=={3:(28,21),5:(341,341)}[m]
    N=mask(f); rankcheck(f,N)
    for a in (1, next(b for b in range(1,Q) if b not in C) if m==3 else q):
        def F(x): return f.power(x,3)^(inv if f.tr[f.times(f.power(a,3),f.power(x,9))//q] else 0)
        inv=f.power(a,Q-2); vals=list(map(F,range(Q)))
        U=set()
        for h in range(1,Q):
            v=[vals[h^x]^vals[h]^vals[x] for x in (1<<j for j in range(2*m))]
            for b in range(1,Q):
                if all(not f.tr[f.times(b,z)//q] for z in v): U.add(b)
        assert len(U)==(Q-1)//3
        W=set(spaces(U,m)); print('full',a,len(W))
        assert len(W)==({1:3}.get(a,0) if m==3 else 1) and W<=lines
        if m==5: assert W=={frozenset(range(q))}
        if m==5 or a==1: assert len(lift(f,N,a))==len(W)
if __name__=='__main__':
    for m in (3,5): check(m)
