"""Independent finite-field tests of Theorem 1 and Proposition 3, v1.

Python >= 3.10, NumPy. No imports from the paper's repository.
Use Newton's binomial basis on whole cyclic words, with ordinary finite
differences for the dual basis. Lucas' theorem identifies its degree filtration
with the weighted digit filtration. All array operations are exact modulo p.
"""
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from itertools import product
from functools import lru_cache
from math import comb
import numpy as np

def words(q, n):
    return np.asarray(list(product(range(q), repeat=n)), dtype=np.int64)

def linear(x, q):
    return np.asarray(x) @ (q**np.arange(x.shape[-1]-1,-1,-1))

@lru_cache(None)
def basis(q,p,n=1):
    # M[x,i] = choose(x,i), C[i,x] = (-1)^(i-x) choose(i,x)
    M = np.asarray([[comb(x,i) % p for i in range(q)] for x in range(q)])
    C = M * (-1)**(np.arange(q)[:,None]+np.arange(q)[None,:]) % p
    for _ in range(1,n):
        M,C = np.kron(M,basis(q,p)[0])%p, np.kron(C,basis(q,p)[1])%p
    assert np.array_equal((C@M)%p,np.eye(q**n))
    return M,C

def eliminate(A, p=3):
    A = A.copy()%p
    pivots = []
    for c in range(A.shape[1]):
        i = len(pivots)
        hits = np.flatnonzero(A[i:,c])
        if not len(hits):
            continue
        j = i + hits[0]
        A[[i,j]] = A[[j,i]]
        A[i] = A[i] * pow(int(A[i,c]),-1,p)%p
        rows = np.flatnonzero(A[:,c])
        rows = rows[rows!=i]
        A[rows] = (A[rows] - A[rows,c,None]*A[i])%p
        pivots.append(c)
        if len(pivots)==A.shape[0]:
            break
    return A[:len(pivots)], pivots

def kernel(A):
    B, piv = eliminate(A)
    free = np.setdiff1d(np.arange(A.shape[1]),piv)
    K = np.zeros((len(free),A.shape[1]), dtype=np.int64)
    K[:,free] = np.eye(len(free),dtype=np.int64)
    K[:,piv] = -B[:,free].T%3
    assert not ((A@K.T)%3).any()
    return K

def rank(A):
    return len(eliminate(A)[1])

def grid(p,q):
    h = q//p
    return (np.arange(p)[:,None,None], np.arange(h)[None,:,None],
            np.arange(q)[None,None,:])

def local(p,q,b):
    # Generate the actual final term, then strip the low digit. Do not use (2).
    r,w,Z = grid(p,q)
    h = q//p
    x = r+p*w
    last = (x+b*(Z-x))%q
    assert not (last%p-r).any()
    M,_ = basis(h,p)
    _,CZ = basis(q,p)
    # L[r,i,j,u,v] = sum_w M_i(w) M_u(w) C_v^Z M_j((x+b(Z-x))//p).
    L = np.einsum('wi,wu,rwzj,vz->rijuv',M,M,M[last//p],CZ,optimize=True)%p
    _,i,j,u,v = L.nonzero()
    assert np.all(v-u <= i+j-(h-1))
    return L

def middle(p,q,a):
    r,w,Z = grid(p,q)
    h = q//p
    x = r+p*w
    y = (x+a*(Z-x))%q
    M,_ = basis(q,p)
    C = np.kron(basis(p,p)[1],basis(h,p)[1])%p
    # First transform in r,w. Then form all moments against M_v(Z)M_k(Z).
    A = (C@M[y].reshape(q,q*q)%p).reshape(q,q,q).transpose(0,2,1)
    E = (M[:,:,None]*M[:,None,:]).reshape(q,q*q)%p
    R = (A.reshape(q*q,q)@E%p).reshape(p,h,q,q,q).transpose(0,1,3,4,2)
    d,u,v,k,l = R.nonzero()
    assert np.all(d+p*u-v <= k+l-(q-1))
    return R

def direct(p,q,a,b):
    r,w,Z = grid(p,q)
    x = r+p*w
    H,G = basis(q//p,p)[0],basis(q,p)[0]
    return np.einsum('wi,rwzj,zk,rwzl->rijkl', H,H[((x+b*(Z-x))%q)//p],
                     G,G[(x+a*(Z-x))%q],optimize=True)%p

def unpack(p,q,a,b):
    h = q//p
    L,R = local(p,q,b),middle(p,q,a)
    L = (L[:,:,:,None,:,:]*basis(p,p)[0][:,None,None,:,None,None])%p
    D = direct(p,q,a,b)
    assert np.array_equal((L.reshape(-1,q*q)@R.reshape(q*q,-1)%p).reshape(D.shape),D)
    return L,R,D

def check_costs():
    for p,q in [(3,9),(3,27),(5,25)]:
        L = sum(local(p,q,b).size for b in range(0,q,p))
        R = sum(middle(p,q,a).size for a in range(q) if a%p>1)
        print(f'q={q}: checked degree implications on {L:,} local and {R:,} global entries')

def short_words(n, weight, ceiling=2):
    if n==0:
        if weight==0:
            yield ()
        return
    for i in range(min(ceiling,weight)+1):
        for t in short_words(n-1,weight-i,ceiling):
            yield (i,)+t

def labels(n,du,dv):
    labels = []
    for u in range((du+dv)//2+1):
        for v in range(du+u+1):
            for d in range(dv-3*u+v+1):
                for row in product(short_words(n,d),short_words(n,u),short_words(n,v,8)):
                    labels.append(row)
    return np.asarray(labels)

def tensor_entries(T, rows, cols):
    A = np.ones((len(rows),len(cols)),dtype=np.int64)
    for j in range(rows.shape[2]):
        idx = tuple(x[:,None] for x in rows[:,:,j].T)+tuple(x[None,:] for x in cols[:,:,j].T)
        A = A * T[idx] %3
    return A

def check_image(n,dc,gc,rows,cols,L,R,D):
    assert all((rows[:,i,:].sum(1)<=dc).all() for i in (1,2))
    assert (cols.sum(2)<=gc).all()
    labs = labels(n,2*dc-2*n,2*gc-8*n)
    left = tensor_entries(L,rows,labs)
    right = tensor_entries(R,labs,cols)
    raw = tensor_entries(D,rows,cols)
    assert np.array_equal(raw,left@right%3)
    res = rank(raw)
    assert res <= len(labs)
    return len(labs),res,len(rows)*len(cols)

def full_2d(dc,gc):
    U = [w for w in product(range(3),repeat=2) if sum(w)<=dc]
    V = [w for w in product(range(9),repeat=2) if sum(w)<=gc]
    return (np.asarray(list(product(words(3,2),U,U))),
            np.asarray(list(product(V,repeat=2))))

def selected_10d():
    # At n=10 the true cut gives 166 labels. Choose tests near each boundary.
    z,o,t = (0,)*10,(1,)*10,(4,)*10
    rows,cols = set(), {(t,t)}
    for w in range(3):
        for v in short_words(10,w):
            rows.add((v,o,o))
    def tweak(t,i,a,j,b):
        return tuple(x+(k==i)*a+(k==j)*b for k,x in enumerate(t))
    for i,j in product(range(10),repeat=2):
        rows.add((z,o,tweak(o,i,-1,j,1)))
        rows.add((z,tweak(o,i,1,j,-1),tweak(o,i,-1,j,1)))
        cols.add((tweak(t,i,1,j,0),t))
        cols.add((t,tweak(t,i,1,j,0)))
        cols.add((tweak(t,i,0,j,1),tweak(t,i,2,j,-1)))
        cols.add((tweak(t,i,2,j,-1),tweak(t,i,0,j,1)))
        cols.add((tweak(t,i,1,j,0),tweak(t,i,0,j,1)))
        cols.add((tweak(t,i,1,j,0),tweak(t,i,2,j,-1)))
        cols.add((tweak(t,i,2,j,-1),tweak(t,i,1,j,0)))
        cols.add((tweak(t,i,3,j,-2),tweak(t,i,0,j,1)))
        cols.add((tweak(t,i,0,j,1),tweak(t,i,3,j,-2)))
    return np.asarray(sorted(rows)),np.asarray(sorted(cols))

def images():
    sets = [(2,2,8,*full_2d(2,8)),(2,3,9,*full_2d(3,9)),(10,10,41,*selected_10d())]
    for a,b in product((2,5,8),(0,3,6)):
        L,R,D = unpack(3,9,a,b)
        stats = [check_image(*case,L,R,D) for case in sets]
        print('a,b',a,b,'(labels, rank, entries)',stats)

if __name__=='__main__':
    check_costs()
    images()
