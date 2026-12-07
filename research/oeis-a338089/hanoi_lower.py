"""Independent integer edge check for a lower bound applying to every legal path."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def verify(data):
    weights=data['weights']
    potential=data['potential']
    width=len(weights)
    assert len(potential)==4**(width-1)

    def index(state):
        return sum(((z-state[-1])%4)*4**j for j,z in enumerate(state[:-1]))

    edges=0
    for short in product(range(4),repeat=width-1):
        src=short+(0,)
        start=potential[index(src)]
        for j,p in enumerate(src):
            q=(p+1)%4
            if any(z==p or z==q for z in src[:j]):
                continue
            dst=src[:j]+(q,)+src[j+1:]
            assert potential[index(dst)]-start<=weights[j]
            edges+=1
    ratio=Fraction(*data['ratio'])
    w=Fraction(0)
    poly=[]
    for c in weights:
        w=ratio*w+c
        poly.append(w)
    assert all(x>0 for x in poly[:-1]) and poly[-1]<=0
    print(width,'disks,',len(potential),'rotation classes,',edges,'legal edge inequalities')
    print('growth bound',ratio,'final polynomial value',poly[-1])


if __name__=='__main__':
    import sys
    verify(json.loads(Path(sys.argv[1]).read_text()))
