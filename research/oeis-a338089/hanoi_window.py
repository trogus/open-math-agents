"""Find and audit inequalities between disk move counts in finite windows."""
from fractions import Fraction
from HanoiPaths import moves


def graph(k):
    # Fix the largest disk on peg zero by rotating after it moves.
    size=4**(k-1)
    mask=size-1
    relabel=tuple(sum((((x>>(2*i))-1)%4)<<(2*i) for i in range(k-1)) for x in range(size))
    return [(x,(y&mask) if d<k-1 else relabel[y&mask],d) for x in range(size)
            for y,d,p in moves(x,k)]


def optimize(k,rate,positive=True):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    edges=graph(k)
    n=4**(k-1)
    a,b,d=np.array(edges).T
    m=len(d)
    j=np.arange(m)
    nz=d>0
    matrix=coo_matrix((np.r_[-np.ones(m),np.ones(m),np.ones(np.sum(nz))],
                       (np.r_[j,j,j[nz]],np.r_[a,b,n+d[nz]-1])),shape=(m,n+k-1)).tocsc()
    obj=np.r_[np.zeros(n),-rate**-np.arange(1,k)]
    ans=linprog(obj,A_ub=matrix,b_ub=(d==0).astype(int),
                bounds=[(None,None)]*n+[(0 if positive else None,None)]*(k-1),method='highs')
    assert ans.success
    return [Fraction(float(x)).limit_denominator(10000) for x in ans.x[n:]]


def certificate(k,coeff):
    from math import lcm
    from collections import deque
    den=lcm(*(x.denominator for x in coeff))
    costs=[den,*[-int(x*den) for x in coeff]]
    n=4**(k-1)
    children=[[] for _ in range(n)]
    for x,y,d in graph(k):
        children[x].append((y,costs[d]))
    potential=[0]*n
    queue=deque(range(n))
    queued=set(queue)
    while queue:
        x=queue.popleft()
        queued.remove(x)
        for y,w in children[x]:
            alt=potential[x]+w
            if alt<potential[y]:
                if alt < -n*max(map(abs,costs)):
                    raise ValueError('negative cycle')
                potential[y]=alt
                if y not in queued:
                    queue.append(y)
                    queued.add(y)
    assert all(potential[y]-potential[x]<=w for x,row in enumerate(children) for y,w in row)
    return costs,potential


if __name__=='__main__':
    import sys
    import numpy as np
    for k in map(int,sys.argv[1:]):
        a=optimize(k,1.69562)
        costs,p=certificate(k,a)
        roots=np.roots(costs)
        rate=max(x.real for x in roots if abs(x.imag)<1e-8)
        print(k,costs,rate,min(p),flush=True)
