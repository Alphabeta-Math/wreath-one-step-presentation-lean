from collections import Counter
from itertools import permutations, product

def cyclic(n):
    return tuple(range(n)), 0, (lambda x,y:(x+y)%n), (lambda x:(-x)%n)

def symmetric(n):
    elts=tuple(permutations(range(n)))
    def mul(x,y): return tuple(x[j] for j in y)
    def inv(x): return tuple(x.index(j) for j in range(n))
    return elts, tuple(range(n)), mul, inv

def wreath_operators(group, mod=None):
    elements,e,mul,inv=group
    def normalize(a):
        return {k: v if mod is None else v % mod for k,v in a.items() if (v if mod is None else v % mod)}
    def join(*args):
        s=Counter()
        for a in args:s.update(a)
        return normalize(s)
    def wmul(a,b):
        s=Counter()
        for (u,v,t),i in a.items():
            for (x,y,r),j in b.items():
                if t: x,y=y,x
                s[mul(u,x),mul(v,y),t^r]+=i*j
        return normalize(s)
    def embed(a): return normalize({(e,x,0):v for x,v in a.items()})
    def power(a,k):
        p={(e,e,0):1}
        for _ in range(k):p=wmul(p,a)
        return p
    z=normalize({(u,inv(u),1):1 for u in elements})
    b=Counter()
    for u,v in product(elements,repeat=2):
        b[mul(mul(mul(inv(v),inv(u)),v),u)]+=1
    b=embed(b)
    zz=wmul(z,z)
    assert wmul(zz,z)==wmul(b,z)
    assert all(wmul(z,embed({u:1}))==wmul(embed({u:1}),z) for u in elements)
    assert all(wmul(b,embed({u:1}))==wmul(embed({u:1}),b) for u in elements)
    for m in range(0,4):
        assert power(z,2*m+1)==wmul(power(b,m),z)
        assert power(z,2*m+2)==wmul(power(b,m),zz)
    cols=[embed({u:1}) for u in elements]+[wmul(embed({u:1}),z) for u in elements]+[wmul(embed({u:1}),zz) for u in elements]
    rows=tuple(product(elements,elements,(0,1)))
    matrix=[[col.get(row,0) for col in cols] for row in rows]
    return elements,e,zz,embed,join,wmul,normalize,matrix

def rank_mod(a,p):
    a=[r[:] for r in a]
    q=0
    for j in range(len(a[0])):
        i=next((i for i in range(q,len(a)) if a[i][j]%p),None)
        if i is None:continue
        a[q],a[i]=a[i],a[q]
        inv=pow(a[q][j],-1,p)
        a[q]=[(v*inv)%p for v in a[q]]
        for i in range(q+1,len(a)):
            if a[i][j]%p:
                coeff=a[i][j]%p
                a[i]=[(u-coeff*v)%p for u,v in zip(a[i],a[q])]
        q+=1
        if q==len(a):break
    return q

for label,group,ring,checks in (
    ('C2',cyclic(2),2,(2,)),
    ('S3',symmetric(3),3,(3,)),
    ('C2',cyclic(2),6,(2,3)),
    ('C2',cyclic(2),None,(3,5)),
    ('S3',symmetric(3),5,(5,)),
    ('C4',cyclic(4),3,(3,)),
):
    g,e,zz,embed,join,wmul,normalize,matrix=wreath_operators(group,ring)
    ranks={p:rank_mod(matrix,p) for p in checks}
    n=len(g)
    if ring and n%ring==0:
        k=1
    elif ring==6:
        k=3
    else:
        k=0
    if k:
        c=embed({u:k for u in g})
        assert c and not wmul(c,zz)
    if ring==6:
        kernel=[]
        for c_values in product(range(ring),repeat=n):
            c=embed(dict(zip(g,c_values)))
            a=embed(dict(zip(g,(-n*v for v in c_values))))
            if not join(a,wmul(c,zz)):
                kernel.append(c_values)
        assert kernel == [(0,0),(0,3),(3,0),(3,3)]
    print(label,'Z' if ring is None else f'Z/{ring}',f'normal-form rank checks {ranks} / {3*n}',
        f'z² support {len(zz)}',f'nonzero annihilator witness {bool(k)}')
