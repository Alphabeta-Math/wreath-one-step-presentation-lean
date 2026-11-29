from collections import Counter
from itertools import permutations, product

def cmul(a,b):
    return tuple(a[i] for i in b)

def dihedral_mul(left, right):
    r,s = left
    p,q = right
    return (r+(-1)**s*p) % 4, (s+q) % 2

def check(elements, mul, identity, modulus):
    element_index = {g:i for i,g in enumerate(elements)}
    inverse = {a: next(b for b in elements if mul(a,b)==identity) for a in elements}
    m = len(elements)
    slices = {
        d: Counter(mul(mul(inverse[y],inverse[d]),y) for y in elements)
        for d in elements if d != identity
    }
    matrices = []
    for weights in slices.values():
        matrix = [[0 for _ in elements] for _ in elements]
        for i,g in enumerate(elements):
            for h, coeff in weights.items():
                matrix[element_index[mul(g,h)]][i] += coeff
        matrices.extend(tuple(row) for row in matrix if any(row))
    matrices = list(set(matrices))
    annihilators = []
    for candidate in product(range(modulus),repeat=m):
        if all(sum(a*b for a,b in zip(row,candidate)) % modulus == 0 for row in matrices):
            annihilators.append(candidate)
    regular = all(a*m % modulus != 0 for a in range(1,modulus))
    assert regular == (len(annihilators) == 1)
    if not regular:
        witness = next(a for a in range(1,modulus) if a*m % modulus == 0)
        assert (witness,)*m in annihilators
        assert all(witness*sum(w.values()) % modulus == 0 for w in slices.values())
    return regular,len(annihilators)

for name,elements,mul,identity,moduli in (
    ('C2',tuple(range(2)),lambda a,b:(a+b)%2,0,[2,3,4]),
    ('C3',tuple(range(3)),lambda a,b:(a+b)%3,0,[2,3,4,6,9]),
    ('S3',tuple(permutations(range(3))),cmul,(0,1,2),[2,3,4,5,6]),
    ('D8',tuple(product(range(4),range(2))),dihedral_mul,(0,0),[2,3,4]),
):
    for modulus in moduli:
        regular, size = check(elements,mul,identity,modulus)
        print(f'{name} mod {modulus}: |H| regular={regular}, base-slice annihilator size={size}')
