from field import Field, shifts, bits
from collections import Counter, defaultdict

def seeds(f,m):
    seen=set()
    for t in range(2,f.q):
        if t in seen: continue
        s=t
        for _ in range(m):
            for i in [1,s,s^1]:
                for j in [1,s,s^1]:
                    if i!=j: seen.add(f.exp[f.log[i]-f.log[j]])
            s=f.sq[s]
        yield t
    assert seen==set(range(2,f.q))

def graph(A,cut):
    # A[y] allowable x mod kernel, additive representatives. Is there a graph of rank 3 in y<cut?
    # Least nonzero y then least y outside it then least y outside first plane.
    for i in sorted(y for y in A if 0<y<cut):
        for a in A[i]:
            B={}
            for j in range(i+1,cut):
                if j<(i^j):
                    vals=A.get(i^j,())
                    z=[b for b in A.get(j,()) if (b^a) in vals]
                    if z: B[j]=z
            for j,Z in B.items():
                for k,W in B.items():
                    if j<k<(j^k) and (j^k) in B:
                        for b in Z:
                            for c in W:
                                if (b^c) in B[j^k]: yield ((i,a),(j,b),(k,c))

def extend(G,A,bound):
    V=[(0,0)]
    for i,a in G: V += [(j^i,b^a) for j,b in V]
    for k,W in A.items():
        if k<bound and all(k<(k^j) for j,b in V[1:]):
            for c in W:
                if all((c^b) in A.get(k^j,()) for j,b in V[1:]): yield (k,c)

def check(m):
    f=Field(m); q=f.q; sh=shifts(q); S=f.slopes[0]
    rows=[0]*q
    for y in range(1,q):
        row=bytearray(q//8)
        for s in S:
            x=f.mul(y,s); row[x//8]|=1<<(x%8)
        rows[y]=sum(b<<(8*i) for i,b in enumerate(row))
    even=((1<<q)-1)//3
    rows=[b & (b>>1) & even for b in rows]
    ct=Counter()
    for t in seeds(f,m):
        ct['seeds']+=1
        h=1<<(t.bit_length()-1); mask=((1<<q)-1)//((1<<h)+1)
        A={}; C=defaultdict(dict); planes=Counter()
        for y in range(1,q):
            b=rows[y]; R=list(bits(b & sh(b,t&~1) & mask))
            if y<128: A[y]=set(R)
            ct['maxR']=max(ct['maxR'],len(R))
            prev={}
            for j,x in enumerate(R):
                for l in range(j):
                    z=R[l]; u=x^z
                    if y<128: C[u].setdefault(y,set()).add(z)
                    if u in prev:
                        for w in prev[u]:
                            v=w^z
                            if u<v<(u^v): planes[u,v]+=1
                            elif u<(u^v)<v: planes[u,u^v]+=1
                        prev[u].append(z)
                    else: prev[u]=[z]
        ct['maxPlanes']=max(ct['maxPlanes'],max(planes.values(),default=0))
        if m==13: assert ct['maxPlanes'] < 128, (t,ct)
        for k,tables in [(2,[A]),(3,C.values())]:
            for D in tables:
                if len(D)<7: continue
                for G in graph(D,1<<(k+4)):
                    ct['triples'+str(k)]+=1
                    if k==3:
                        # Reconstruct remaining rows for y=128..255 by using the common shift.
                        u0=next(u for u,d in C.items() if d is D)
                        for y in range(128,256):
                            b=rows[y]; X=b & sh(b,t&~1) & mask
                            D[y]={x for x in bits(X) if x<(x^u0) and (X>>(x^u0))&1}
                    for p in extend(G,D,1<<(k+5)):
                        ct['four'+str(k)]+=1
                        print('needs followup',t,k,G,p,flush=True)
    if m==13:
        assert ct['seeds']==105
        assert ct['four2']==ct['four3']==0, ct
        print('PASS: no rank-4 lift at k=2,3; all direction counts <128')
    print(m,ct,flush=True)
    return ct

if __name__=='__main__':
    for m in (5,7,13): check(m)
