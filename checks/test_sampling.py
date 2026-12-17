"""Direct summand sampling in H=(Z/9)^3 and exact inequalities in Theorem 1."""
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from math import factorial, gcd
from itertools import product
from fractions import Fraction as Q
import numpy as np
from test_contraction import words,linear

def direct_summands():
    X = words(9,3)
    primitive = np.any(X%3!=0,axis=1)
    U = X[primitive]
    # One representative from each unit orbit of primitive vectors.
    norm = lambda v: tuple(int(a)*pow(next(int(b) for b in v if b%3),-1,9)%9 for a in v)
    reps = np.asarray(sorted(set(map(norm,U))))
    assert len(reps)==len(U)//6==117
    lines = [linear((np.arange(9)[:,None]*v)%9,9) for v in reps]
    planes = [np.flatnonzero((X@v)%9==0) for v in reps]
    assert len({tuple(sorted(row)) for row in lines})==len(lines)
    assert len({tuple(row) for row in planes})==len(planes)
    for k,summands in [(1,lines),(2,planes)]:
        hits = np.zeros(len(X),dtype=int)
        for H in summands:
            assert len(H)==9**k and int(primitive[H].sum())==9**k-3**k
            hits[H]+=1
        assert np.all(hits[primitive]*len(U)==len(reps)*(9**k-3**k))
        prob=Q(9**k,len(X))*Q(9**k-3**k,len(U))
        assert prob<=Q(9**k,len(X))**2
        print(f'k={k}: {len(summands)} summands, {len(U)} primitive differences, '
              f'pair probability {prob}, cap {Q(9**k,len(X))**2}')

def constants():
    eps, delta = Q(1,10),Q(1,30)
    c1 = Q(3-1,6*(3+1))
    tau = Q(6,9**2-1)*eps**2
    assert tau==Q(3,4000)<Q(6,3**2-1)*delta**2
    assert 4*delta+2*eps==Q(1,3)
    assert 10*Q(10,9)**9 < Q(80,27)**3 < (3*(1-tau))**3
    assert tau*c1==Q(1,16000)
    assert sum(Q(11,10)**k/factorial(k) for k in range(10))>3
    assert Q(1,16000)*Q(10,11)==Q(1,17600)
    # Every normalisation of four distinct terms in (Z/9), every step.
    checked=0
    for indices in product(range(9),repeat=4):
        u,v,w,z=indices
        if len(set(indices))<4 or len({u%3,v%3,w%3,z%3})!=3 or (u-z)%3:
            continue
        inv=pow(v-u,-1,9)
        a,b=(w-u)*inv%9,(z-u)*inv%9
        assert a%3==2 and b in (3,6) and gcd(b-a,9)==1
        for x,d in product(range(9),repeat=2):
            step=(v-u)*d%9
            assert gcd(d,9)==gcd(step,9)
            assert [(x+i*d)%9 for i in indices]==[(x+u*d+i*step)%9 for i in (0,1,a,b)]
            checked+=1
    for d in words(9,3):
        four = {tuple(i*d%9) for i in range(4)}
        assert (len(four)==4)==bool(np.any(d%3))
    print('Exact rate and count inequalities passed,',checked,'normalisations, 729 steps')

if __name__=='__main__':
    direct_summands()
    constants()
