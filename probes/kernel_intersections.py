"""Exhaust every crossed homomorphism on a four-coordinate subdirect product."""
import itertools
import json

# H = (F3)^2 semidirect C2, which inverts both translations. Each of four
# lines presents S3, acting on F2^2 by permuting the three nonzero vectors.
H = list(itertools.product(range(3),range(3),range(2)))
forms = [(1,0),(0,1),(1,1),(1,2)]
nonzero = (1,2,3)


def multiply(g,h):
    a,b,s = g
    c,d,t = h
    return ((a+(-1)**s*c)%3,(b+(-1)**s*d)%3,s^t)


def act(form,g,v):
    if v==0:
        return 0
    a,b,s=g
    i=nonzero.index(v)
    return nonzero[(form[0]*a + form[1]*b + (-1)**s*i)%3]


def solutions(rows,n):
    pivots = {}
    for row in rows:
        while row:
            i=row.bit_length()-1
            if i in pivots:
                row ^= pivots[i]
            else:
                pivots[i]=row
                break
    free=[i for i in range(n) if i not in pivots]
    for bits in itertools.product((0,1),repeat=len(free)):
        word=sum(b<<i for i,b in zip(free,bits))
        for i,r in sorted(pivots.items()):
            if (r&word).bit_count()%2:
                word |= 1<<i
        yield word


def cocycles(form):
    rows=[]
    for ig,g in enumerate(H):
        for ih,h in enumerate(H):
            ip=H.index(multiply(g,h))
            for j in (0,1):
                row=(1<<(2*ip+j)) ^ (1<<(2*ig+j))
                for k in (0,1):
                    if (act(form,g,1<<k)>>j)&1: row ^= 1<<(2*ih+k)
                rows.append(row)
    for w in solutions(rows,2*len(H)):
        t={g:(w>>(2*i))&3 for i,g in enumerate(H)}
        assert all(t[multiply(g,h)]==t[g]^act(form,g,t[h]) for g in H for h in H)
        yield t


def main():
    kernels=[{g for g in H if all(act(f,g,v)==v for v in (1,2))} for f in forms]
    joint=set.intersection(*kernels)
    results=[]
    for j,f in enumerate(forms):
        cs=list(cocycles(f))
        assert all({c[g] for g in kernels[j]}=={c[g] for g in joint} for c in cs)
        # A nonzero translation test: attach a copy of the root module as a
        # split normal kernel and take projection b(v,h)=v (or v+c(h)).
        assert all({v^c[g] for v in range(4) for g in joint} ==
                   {v^c[g] for v in range(4) for g in kernels[j]} == set(range(4)) for c in cs)
        results.append(dict(line=f,cocycles=len(cs),size_ker=len(kernels[j]),
                            isolated_image_size=1,split_translation_image_size=4))
    print(json.dumps(dict(order=len(H),intersection_size=len(joint),slices=results),indent=2))


if __name__=='__main__':
    main()
