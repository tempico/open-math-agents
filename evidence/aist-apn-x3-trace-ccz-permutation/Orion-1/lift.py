from field import Field

def mask(f):
    # Membership for Tr(beta*x^3 + x^9), not the full switched function.
    q=f.q; N=bytearray(q*q)
    sq=[f.times(i*q,i*q) for i in range(q)]
    def square(x): return f.sq[x%q]^sq[x//q]
    for d in [1]+[s+q for s in sorted(f.slopes[0])]:
        inv=f.power(d,q*q-2)
        cols=[(f.mul(d%q,i)+q*f.mul(d//q,i)) for i in range(q)]
        for j in range(q-1):
            v=f.exp[q-1-j]; r1=f.mul(inv%q,v)+q*f.mul(inv//q,v)
            b=cols[f.exp[j]]; r2=square(b)
            y=square(square(r2))^r2^r1
            N[y]=1; N[y^square(square(r1))]=1
    return N

def rankcheck(f,N):
    q=f.q; n=(q*q).bit_length()-1
    P=[1<<i for i in range(n)]
    def fun(x,b): return f.tr[(f.times(b,f.power(x,3))^f.power(x,9))//q]
    for b in range(q*q):
        basis={}; vals=[fun(x,b) for x in P]
        for i,x in enumerate(P):
            z=sum(y*(fun(x^y,b)^vals[i]^vals[j]) for j,y in enumerate(P))
            while z:
                h=z.bit_length()
                if h not in basis: basis[h]=z; break
                z^=basis[h]
        assert (len(basis)<n)==bool(N[b]), b

def lift(f,N,a):
    q=f.q; tr=f.tr; mul=f.mul; times=f.times
    ans=[]; tested=0; tried=0; longest=0
    if a==1: ans.append(('inside',1))
    for s in range(q):
        c=times(a,s+q)
        if f.power(c,(q*q-1)//3)!=1: continue
        tested+=1
        X=[times(c,x) for x in range(q) if not tr[x]]
        for y in range(q):
            x=1^tr[mul(s^1,y)]
            b=times(c,x+q*y)
            for i,v in enumerate(X):
                if not N[b^v]:
                    longest=max(longest,i); tried+=i+1; break
            else:
                tried+=len(X); ans.append((s,y))
    print('a',a,'lines away',tested,'cosets',tested*q,'queries',tried,'longest failing prefix',longest,'solutions',ans,flush=True)
    return ans

if __name__=='__main__':
    for m in (3,5,13):
        f=Field(m); q=f.q; N=mask(f); print('m',m,'mask',N.count(1),flush=True)
        if m<=5: rankcheck(f,N)
        for a in [1,q]:
            if m==3 and a==q: continue  # w is a cube here
            ans=lift(f,N,a)
            if m>3: assert ans==([('inside',1)] if a==1 else [(1,0)])
