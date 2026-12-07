"""Recursive legal paths using periodic parking configurations on the two free pegs."""
from itertools import product


def levels(width, stop, alternating=False):
    import numpy as np
    if alternating:
        types=sorted({(p,)*(width+2) for p in range(4)} |
                     {tuple((p+b)%4 for b in prefix+(bit,1-bit))
                      for p in range(4) for prefix in product(range(2),repeat=width)
                      for bit in (0,1)})
    else:
        types=list(product(range(4),repeat=width))
    idx={t:j for j,t in enumerate(types)}
    startpeg=np.array([t[0] for t in types])
    shift=np.array([idx[t[1:]+(t[-2:-1] if alternating else t[:1])] for t in types])
    parking=[[idx[t] for t in types if all(z in ((p+2)%4,(p+3)%4) for z in t)]
             for p in range(4)]
    on=[np.nonzero(startpeg==i)[0] for i in range(4)]
    d=np.zeros((len(types),len(types)),dtype=np.int64)
    for n in range(1,stop+1):
        new=np.empty_like(d)
        for p in range(4):
            source=on[p]
            cur=d[shift[source],:]
            for k in range(4):
                q=(p+k)%4
                new[np.ix_(source,on[q])]=cur[:,shift[on[q]]]
                if k<3:
                    mids=parking[q]
                    cur=np.minimum.reduce([cur[:,j,None]+1+d[j,:] for j in mids])
        d=new
        yield n,d,types


if __name__=='__main__':
    import sys
    for n,d,types in levels(int(sys.argv[1]),int(sys.argv[2]),len(sys.argv)>3):
        print(n,int(d[0,-1]),flush=True)
