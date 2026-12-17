"""Independent supported-space tests for q=9, n=2. See test_contraction.py."""
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from fractions import Fraction as Q
from itertools import product
from random import Random
from collections import Counter
import numpy as np
from test_contraction import basis, words, linear, labels, eliminate, kernel, rank

R,G = words(3,2),words(9,2)
I = linear(R[:,None,:]+3*R[None,:,:],9)
RES = linear(G%3,3)
SUF = linear(G//3,3)
assert np.array_equal(I[RES,SUF],np.arange(81))
S,T = np.indices((9,9))
U0,V0 = linear((2*R[T]-R[S])%3,3),S
assert len(set(zip(U0.flatten(),V0.flatten())))==81

def support(A, q, cut):
    C = basis(q,3,2)[1]
    high = C[words(q,2).sum(1)>cut]
    K = kernel(high[:,A])
    F = np.zeros((len(K),q*q),dtype=np.int64)
    F[:,A] = K
    assert not (high@F.T%3).any()
    return F

def lifts(V,order):
    # Recompute each kernel independently. Keep actual lifts to all 81 points.
    prohibited = []
    result = {}
    for r in order:
        L = kernel(V[:,prohibited].T) @ V%3
        pivots = eliminate(L[:,I[r]].T)[1]
        result[r] = L[pivots]
        prohibited.extend(I[r])
    assert sum(len(x) for x in result.values())==len(V)
    return result

def candidates(a,b,rng):
    X,Z = G[:,None,:],G[None,:,:]
    third = linear((X+a*(Z-X))%9,9)
    last = linear((X+b*(Z-X))%9,9)
    edges = {frozenset((int(i),int(j),int(third[i,j]),int(last[i,j])))
             for i,j in zip(*(RES[:,None]!=RES).nonzero())}
    assert all(len(edge)==(3 if b==0 else 4) for edge in edges)
    incident = [[tuple(edge-{i}) for edge in edges if i in edge] for i in range(81)]
    cap = [0,1,3,4]
    tests = [np.isin(RES,cap)]
    for t in range(13):
        A = np.zeros(81,dtype=bool)
        perm = list(range(81))
        rng.shuffle(perm)
        if t%2==0:
            perm.sort(key=lambda i:RES[i]!=0)
        if t%3==0:
            perm.sort(key=lambda i:RES[i] not in cap)
        for i in perm:
            if not any(all(A[j] for j in others) for others in incident[i]):
                A[i] = True
        tests.append(A)
    for A in tests:
        keep = A[:,None]&A[None,:]&A[third]&A[last]
        assert not (keep&(RES[:,None]!=RES)).any()
        yield A,third,last

def paired(A,B):
    return (A[:,None,:]*B[None,:,:]%3).reshape(len(A)*len(B),A.shape[1])

def matrix(U,F,J,w,v,z,u):
    return paired(U[:,w],U[:,v]) @ paired(F[:,z],J[:,u]).T%3

def instance(A,third,last,lc,gc,rng):
    order = list(range(9))
    rng.shuffle(order)
    B = A[I]
    V = support(A,9,gc)
    F,J = lifts(V,order),lifts(V,order[::-1])
    totals = Counter(sets=1)
    residues = []
    blocks = []
    mu = Q(0)
    for r in order:
        B0 = B[r]
        b = int(B0.sum())
        U = support(B0,3,lc)
        F0,J0 = F[r][:,I[r]],J[r][:,I[r]]
        # Unrestricted flattening and rank loss for both outcomes.
        w,z = (B0[:,None]&B0[None,:]&B0[U0]&B0[V0]).nonzero()
        u,v = U0[w,z],V0[w,z]
        flat = np.zeros((81,81),dtype=np.int64)
        flat[9*w+z,9*u+v] = 1
        assert rank(flat)==len(w)
        restricted = np.kron(U,F0) @ flat @ np.kron(J0,U).T %3
        exact_loss = 2*b*b - len(U)*(len(F0)+len(J0))
        assert len(w)-rank(restricted)<=exact_loss<=b*(4*b-2*len(U)-len(F0)-len(J0))
        if b:
            mu += Q(len(w),9*b)
        # Direct evaluation over all suffixes and Z. Support is enforced
        # through the values of the functions, not through an incidence mask.
        W,Z = np.indices((9,81)).reshape(2,-1)
        x = I[r,W]
        raw = matrix(U,V,V,W,SUF[last[x,Z]],Z,third[x,Z])
        block = matrix(U,V[:,I[r]],V[:,I[r]],w,v,z,u)
        assert np.array_equal(raw,block)
        blocks.append(raw)
        totals['entries'] += raw.size
        totals['pairs'] += len(w)
        totals['local_loss'] += b-len(U)
        if restricted.any():
            residues.append(r)
            # Evaluate with the lifted global functions on every fibre.
            for s in order:
                Us = support(B[s],3,lc)
                xs = I[s,W]
                H = matrix(Us,F[r],J[r],W,SUF[last[xs,Z]],Z,third[xs,Z])
                assert H.any()==(s==r)
    dim = rank(np.vstack(blocks))
    totals['detected'] = len(residues)
    totals['image'] = dim
    totals['nonempty_image'] = int(dim>0)
    assert len(residues)<=dim<=len(labels(2,2*lc-4,2*gc-16))
    assert mu<=len(residues)+Q(2*(totals['local_loss']+int(A.sum())-len(V)),9)
    return totals

def check_supported():
    rng = Random(17122026)
    results = {(2,8):Counter(),(3,9):Counter(),(3,10):Counter()}
    for a,b in product((2,5,8),(0,3,6)):
        for A,third,last in candidates(a,b,rng):
            for lc,gc in results:
                results[lc,gc].update(instance(A,third,last,lc,gc,rng))
    for cuts,v in results.items():
        print('q=9, n=2, cuts',cuts,dict(v))
    assert results[3,10]['detected']>0

def check_deletion():
    # Enumerate all nonempty subsets of F_3^2. Every affine subspace
    # is listed for k=0,1,2. Check the primitive-pair expectation and
    # actually perform the deletion in each intersection.
    planes = [[frozenset([i]) for i in range(9)],
              list({frozenset([i,j,int(U0[i,j])]) for i,j in product(range(9),repeat=2) if i!=j}),
              [frozenset(range(9))]]
    count = 0
    for mask in range(1,512):
        A = {i for i in range(9) if mask>>i&1}
        prim = [(i,j,int(U0[i,j])) for i,j in product(sorted(A),repeat=2) if i!=j and U0[i,j] in A]
        T = len(prim)+len(A)
        mu = Q(T,9*len(A))
        alpha = Q(len(A),9)
        # Stronger here as log 3 > 1 and 0 < mu <= 1.
        assert alpha**12 <= mu
        for k,copies in enumerate(planes):
            seen = hits = 0
            for C in copies:
                active = A & C
                seen += len(active)
                for e in prim:
                    if set(e)<=C:
                        hits += 1
                    if set(e)<=active:
                        active.remove(e[0])
                assert all(not set(e)<=active for e in prim)
                # Exact extremal sizes at k=0,1,2.
                assert len(active) <= [1,2,4][k]
                count += 1
            assert Q(seen,len(copies))==alpha*3**k
            assert Q(hits,len(copies))==Q(len(prim)*3**k*(3**k-1),9*8)
            assert Q(hits,len(copies))<=T*Q(3**k,9)**2
    print('Nonempty B and affine copies checked:',count)

if __name__=='__main__':
    check_deletion()
    check_supported()
