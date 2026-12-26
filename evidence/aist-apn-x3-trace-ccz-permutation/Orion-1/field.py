# K = GF(2^m) in polynomial basis; E=K[w], w^2=w+1, m odd.
class Field:
    def __init__(self,m):
        q = self.q = 1<<m
        mod = {3:0xb,5:0x25,7:0x83,13:0x201b}[m]
        e=[]; l=[-1]*q; x=1
        for i in range(q-1):
            assert l[x]==-1 and x
            l[x]=i; e.append(x); x<<=1
            if x>=q: x^=mod
        assert x==1
        self.log=l; self.exp=e*3
        self.sq=[self.mul(i,i) for i in range(q)]
        self.tr=[]
        for i in range(q):
            x=i; t=0
            for _ in range(m): t^=x; x=self.sq[x]
            assert t in (0,1) and x==i
            self.tr.append(t)
        self.slopes=[set(),set(),set()]
        for s in range(q):
            c=self.power(s+q,(q*q-1)//3)
            self.slopes[[1,q,q+1].index(c)].add(s)
        assert list(map(len,self.slopes))==[(q-2)//3,(q+1)//3,(q+1)//3]
    def mul(self,x,y): return self.exp[self.log[x]+self.log[y]] if x and y else 0
    def times(self,a,b):
        q=self.q; x,y=a%q,a//q; u,v=b%q,b//q
        return (self.mul(x,u)^self.mul(y,v))+q*(self.mul(x^y,u^v)^self.mul(x,u))
    def power(self,x,n):
        b=1
        while n:
            if n&1: b=self.times(b,x)
            x=self.times(x,x); n>>=1
        return b

def shifts(q):
    masks=[]; d=1
    while d<q:
        masks.append(((1<<q)-1)//((1<<d)+1)); d*=2
    def shift(b,x):
        while x:
            d=x&-x; x-=d; mask=masks[d.bit_length()-1]
            b=((b&mask)<<d)|((b>>d)&mask)
        return b
    return shift

def bits(n):
    while n:
        u=n&-n; n-=u; yield u.bit_length()-1
