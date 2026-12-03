"""Odd-characteristic scope tests, with a proper true projection (stdlib only)."""
from itertools import product

P = 3
vars_ = range(4)
field = range(P)
labels = tuple(product(field, field))

def maltsev(a, b, c):
    return (c[0] if a[0] == b[0] else a[0], (a[1] - b[1] + c[1]) % P)

def solution(n, i, j):
    return tuple((n, s % P) for s in (i, j, i + j, j - i))

omega = tuple(solution(n, i, j) for n, i, j in product(field, repeat=3))
word = ((solution(1, 0, 1), solution(0, 1, 0)),
        (solution(2, 2, 2), solution(0, 2, 1)))
base = solution(0, 1, 0)

def gauge(x, q):
    n, s = q
    return ((x + 1) * n + (x + 2) * s * n + s * s + (n == (x % 3))) % P

def twist(x, a, b, c):
    return (gauge(x, maltsev(a,b,c)) - gauge(x,a) + gauge(x,b) - gauge(x,c)) % P

def run(x, q):
    z = 0
    for a, b in word:
        z += twist(x, q, a[x], b[x])
        q = maltsev(q, a[x], b[x])
    return q, z % P

core = {tuple(run(x, t[x])[0] for x in vars_) for t in omega}
assert base in core and len(core) == 9
anchor_image = tuple(run(x, base[x])[0] for x in vars_)
assert anchor_image != base
# Every translation acts bijectively on the pair of independent field parameters.
# Thus every image has at least nine points, and this specific word is minimal.

rows = (((0,1,2), (1,1,-1)), ((0,1,3), (-1,1,-1)),
        ((2,3), (1,1)), ((1,2,3), (2,-1,-1)))

def residue(coeff, z):
    return sum(c*a for c,a in zip(coeff,z)) % P

def raw_rhs(index, u):
    return (1, 2, 1 + u[0][1], u[0][1])[index] % P

def rhs(i, scope, coeff, u):
    return (raw_rhs(i,u) + residue(coeff, [gauge(x,q) for x,q in zip(scope,u)])) % P

def restrict(v, scope):
    return tuple(v[x] for x in scope)

def encoded(x, q, z, u, w, normalized=True):
    j = anchor_image[x]
    d = maltsev(u, j, q)
    l, t = run(x,d)
    correction = twist(x,u,j,q) + t
    if normalized:
        correction -= run(x,base[x])[1]
    return l, (w + z + correction) % P

def check_odd():
    checked = broken = total_label_tuples = 0
    for i, (scope, coeff) in enumerate(rows):
        core_labels = {restrict(t,scope) for t in core}
        real_labels = {restrict(t,scope) for t in omega}
        total_label_tuples += len(real_labels)
        vr = rhs(i,scope,coeff,restrict(base,scope))
        source, target = set(), set()
        for u in core_labels:
            for w in product(field, repeat=len(scope)):
                value = residue(coeff,w)
                if value == (rhs(i,scope,coeff,u) - vr) % P:
                    source.add(tuple(zip(u,w)))
                if value == rhs(i,scope,coeff,u):
                    target.add(tuple(zip(u,w)))
        assert tuple((base[x],0) for x in scope) in source
        for q in real_labels:
            for z in product(field,repeat=len(scope)):
                if residue(coeff,z) != rhs(i,scope,coeff,q):
                    continue
                def moved(normalize):
                    return {tuple(encoded(x,t,b,u,w,normalize) for x,t,b,(u,w) in zip(scope,q,z,point))
                            for point in source}
                assert moved(True) == target
                broken += moved(False) != target
                checked += 1
    true_last = {restrict(t,rows[-1][0]) for t in omega}
    # The final primitive allocation places no equation on quotient labels.
    assert len(true_last) == 27 < len(labels) ** 3
    liftable = set()
    for q in omega:
        for z in product(field,repeat=4):
            if all(residue(coeff,restrict(z,scope)) == rhs(i,scope,coeff,restrict(q,scope))
                   for i,(scope,coeff) in enumerate(rows)):
                liftable.add(q)
    assert len(liftable) == 9 and broken > 0
    return {'field':P, 'quotient_solutions':len(omega), 'minimum_image':len(core),
            'liftable_quotient_solutions':len(liftable), 'last_primitive_quotient_tuples':len(labels)**3,
            'last_true_projection_tuples':len(true_last), 'local_lift_transports_checked':checked,
            'local_transports_failing_when_reference_shift_is_omitted':broken}

if __name__ == '__main__':
    import json
    print(json.dumps(check_odd(),indent=2))
