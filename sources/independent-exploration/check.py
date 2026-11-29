from collections import Counter
from itertools import permutations, product

def cmul(a, b):
    return tuple(a[i] for i in b)

def check(elements, mul, identity):
    inverse = {a: next(b for b in elements if mul(a,b)==identity) for a in elements}
    n = len(elements)
    gid = (identity, identity, 0)

    def gmul(left, right):
        a,b,i = left
        c,d,j = right
        if i:
            c,d = d,c
        return mul(a,c), mul(b,d), (i+j) % 2

    def ga_mul(left, right):
        result = Counter()
        for x,c in left.items():
            for y,d in right.items():
                result[gmul(x,y)] += c*d
        return result

    z = Counter((x,inverse[x],1) for x in elements)
    z2 = ga_mul(z,z)
    z3 = ga_mul(z2,z)
    b = Counter(
        (identity, mul(mul(inverse[v],inverse[u]),mul(v,u)),0)
        for u,v in product(elements,repeat=2)
    )
    assert z3 == ga_mul(b,z)
    for a,d,i in product(elements,elements,range(2)):
        g = {(a,d,i): 1}
        assert ga_mul(g,z) == ga_mul(z,g)
    for x in elements:
        j_x = Counter(mul(mul(inverse[y],inverse[x]),y) for y in elements)
        assert j_x == Counter({k[1]: v for k,v in z2.items() if k[0]==x})

    powers_z = [{gid: 1},z,z2,z3]
    powers_b = [{gid: 1},b]
    for k in range(4,11):
        powers_z.append(ga_mul(powers_z[-1],z))
    for k in range(2,6):
        powers_b.append(ga_mul(powers_b[-1],b))
    for k in range(1,11):
        assert powers_z[k] == ga_mul(powers_b[(k-1)//2],(z2,z)[k%2])

    columns = [
        ga_mul({(identity,a,0):1},seed)
        for seed in ({gid:1},z,z2) for a in elements
    ]
    # Exact rank over Q via fraction-free elimination of the integer column vectors.
    vectors = [[column.get(g,0) for g in product(elements,elements,range(2))] for column in columns]
    pivots = []
    for column in vectors:
        for position, pivot in pivots:
            x = column[position]
            if x:
                column = [pivot[position]*a - x*b for a,b in zip(column,pivot)]
        position = next((i for i, coefficient in enumerate(column) if coefficient),None)
        assert position is not None
        pivots.append((position,column))
    assert len(pivots) == 3*n
    return n, sorted(b.values()), len(pivots)

def dihedral_mul(left, right):
    r,s = left
    p,q = right
    return (r+(-1)**s*p) % 4, (s+q) % 2

for name,elements,mul,identity in (
    ('C2',tuple(range(2)),lambda a,b:(a+b)%2,0),
    ('C3',tuple(range(3)),lambda a,b:(a+b)%3,0),
    ('S3',tuple(permutations(range(3))),cmul,(0,1,2)),
    ('D8',tuple(product(range(4),range(2))),dihedral_mul,(0,0)),
):
    n, commutator_mult, rank = check(elements,mul,identity)
    print(f'{name}: |H|={n}, commutator-sum coefficient multiset={commutator_mult}, basis rank={rank}. Cubic, centrality, square, and powers through 10 pass.')
