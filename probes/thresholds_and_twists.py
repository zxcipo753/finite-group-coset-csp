"""Exact finite-field probes for the two Goel obstructions and a pinned Tseitin test."""
from itertools import permutations, product
import json
from math import gcd
from pathlib import Path

import networkx as nx
import numpy as np


def rank_mod(rows, p):
    a = np.array(rows, dtype=int) % p
    row = 0
    for col in range(a.shape[1]):
        pivot = next((j for j in range(row, len(a)) if a[j, col]), None)
        if pivot is None:
            continue
        a[[row, pivot]] = a[[pivot, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, p) % p
        for j in range(len(a)):
            if j != row:
                a[j] = (a[j] - a[j, col] * a[row]) % p
        row += 1
    return row


def parity(t):
    return sum(a > b for i, a in enumerate(t) for b in t[i+1:]) % 2


def gf4mul(a, b):
    # x^2 = x + 1, in the basis 1,x
    c = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return c ^ (7 if c & 4 else 0)


def mm(A, B):
    return tuple(gf4mul(A[2*i], B[j]) ^ gf4mul(A[2*i+1], B[2+j])
                 for i in range(2) for j in range(2))


def bits(v):
    return [(z >> j) & 1 for z in v for j in range(2)]


def odd_probe():
    sl = [v for v in product(range(4), repeat=4)
          if gf4mul(v[0], v[3]) ^ gf4mul(v[1], v[2]) == 1]
    unit = (1,0,0,1)
    a = next(g for g in sl if mm(g,mm(g,g)) == unit and g != unit)
    basis = [tuple(t if j == i else 0 for j in range(4)) for i in range(4) for t in (1,2)]
    left = [[a ^ b for a,b in zip(bits(mm(g,v)),bits(v))] for v in basis for g in [a]]
    right = [[a ^ b for a,b in zip(bits(mm(v,g)),bits(v))] for v in basis for g in [a]]
    # (L_a - I)(R_a - I) over F2.
    cross = [bits(tuple(x ^ y ^ z ^ w for x,y,z,w in zip(mm(a,mm(v,a)),mm(a,v),mm(v,a),v))) for v in basis]
    assert [rank_mod(v,2) for v in [left,right,cross]] == [8,8,8]
    # Pauli model of the extraspecial group, signed permutations on F2^4.
    E = {tuple(((-1)**(c+((v&i).bit_count()%2)))*(1+(i^u)) for i in range(16))
         for u,v,c in product(range(16),range(16),range(2))}
    assert len(E) == 512
    return dict(sl2_4=len(sl),left_rank=8,right_rank=8,cross_difference_rank=8,
                signed_permutations_in_extraspecial_group=len(E))


def even_probe():
    A = [g for g in permutations(range(5)) if not parity(g)]
    g = (1,2,3,4,0)
    vs = np.eye(5,dtype=int)[:4] - np.eye(5,dtype=int)[4]
    rect = np.array([np.outer(v,w) for v in vs for w in vs])
    left = rect[:,g,:] - rect
    right = rect[:,:,g] - rect
    mixed = left[:,:,g] - left
    rank = [rank_mod(m.reshape(-1,25),3) for m in (rect,left,right,mixed)]
    assert rank == [16]*4
    supports = {tuple((i,j) for i in range(5) for j in range(5) if m[i,j] % 3)
                for m in rect}
    assert len(supports)==16
    # Permute 25 blocks of 3 letters; a nonzero phase cycles its own block.
    v = rect[0]
    block = tuple(3*(5*g[i]+j)+(b+int(v[i,j]))%3
                  for i,j,b in product(range(5),range(5),range(3)))
    assert sorted(block)==list(range(75)) and parity(block)==0
    return dict(factor_order=len(A),ranks_basis_left_right_mixed=rank,
                example_permutation_degree=len(block),example_permutation_parity=parity(block),
                order_L25=3**16*len(A)**2, binary_dimension_bound_from_elementary_3_rank=2*16)


def twist_test(name, graph, p, A):
    # Sum the scope equations using the edge orientation from low to high endpoint.
    nodes=sorted(graph.nodes)
    edges=sorted((min(x,y),max(x,y)) for x,y in graph.edges)
    D=np.zeros((len(nodes),len(edges)),dtype=int)
    for j,(x,y) in enumerate(edges):
        D[nodes.index(x),j]=1
        D[nodes.index(y),j]=-1
    assert not np.any(D.sum(axis=0))
    assert nx.is_connected(graph)
    b=np.zeros((len(nodes),len(A)),dtype=int)
    b[0,0]=1
    # A fixes the quotient choice at one edge. The same marginal reaches each vertex.
    rhs=b@A.T % p
    assert np.any(rhs.sum(axis=0)%p)
    d=rank_mod(D,p)
    assert rank_mod(np.column_stack((D,rhs)),p)==d+1
    assert rank_mod(np.column_stack((D,np.zeros_like(rhs))),p)==d
    return dict(graph=name,vertices=len(nodes),edges=len(edges),width=int(np.abs(D).sum(axis=1).max()),
                girth=int(nx.girth(graph)),prime=p,incidence_rank=d,augmented_rank=d+1)


def main():
    # Char. 2: a permutation of the 25 F4 lines, restricted to 50 binary coordinates.
    g=(1,2,3,4,0)
    grid=[5*g[i]+j for i in range(5) for j in range(5)]
    A2=np.kron(np.eye(25,dtype=int)[grid],np.eye(2,dtype=int))
    # Odd characteristic: a Pauli translation on the 16-dimensional spin space.
    A3=np.eye(16,dtype=int)[[i^1 for i in range(16)]]
    # Incidence graph W(3,2), the Tutte-Coxeter graph.
    points=list(range(1,16))
    def perp(x,y):
        return ((((x&3)&(y>>2)).bit_count()+((x>>2)&(y&3)).bit_count())%2)==0
    lines=sorted({tuple(sorted((x,y,x^y))) for x in points for y in points if x!=y and perp(x,y)})
    tc=nx.Graph((x,16+j) for j,line in enumerate(lines) for x in line)
    out=dict(odd_characteristic=odd_probe(),characteristic_two=even_probe(),
             twisted_fiber=[twist_test(n,h,p,a) for n,h in [('Heawood',nx.heawood_graph()),('Tutte-Coxeter',tc)]
                            for p,a in [(2,A2),(3,A3)]])
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    main()
