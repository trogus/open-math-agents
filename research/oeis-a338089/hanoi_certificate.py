"""Check the 45-rule Hanoi path certificate using only Python integers."""
import json
from pathlib import Path


def tail(t):
    return t[1:]+t[-2]


def transform(t, origin, sign):
    return ''.join(str((sign*(int(p)-origin))%4) for p in t)


def canonical(a,b):
    return min((transform(a,int(a[0]),1),transform(b,int(a[0]),1)),
               (transform(b,int(b[0]),-1),transform(a,int(b[0]),-1)))


def inspect(rows):
    ids={(r['from'],r['to']):i for i,r in enumerate(rows)}
    assert len(ids)==len(rows)
    moves=[]
    children=[]
    for i,r in enumerate(rows):
        a,b=r['from'],r['to']
        assert (a,b)==canonical(a,b)
        stations=[tail(a),*r['park'],tail(b)]
        p=int(a[0])
        for t in r['park']:
            assert len(t)==7 and all(int(z) in ((p+2)%4,(p+3)%4) for z in t)
            p=(p+1)%4
        assert p==int(b[0])
        moves.append(len(r['park']))
        children.append([ids[canonical(x,y)] for x,y in zip(stations,stations[1:])])
    top=ids[canonical('0000000','3333333')]
    costs=[[0]*len(rows)]
    for _ in range(10):
        costs.append([m+sum(costs[-1][j] for j in js) for m,js in zip(moves,children)])
    assert [v[top] for v in costs]==[0,3,10,21,40,75,134,233,400,683,1166]
    residual=[costs[10][j]-costs[9][j]-costs[8][j]-costs[7][j]+2*costs[5][j]
              for j in range(len(rows))]
    assert residual[top]==0
    assert all(sum(residual[j] for j in js)==-r for r,js in zip(residual,children))
    return moves,children,top,costs,residual


if __name__=='__main__':
    import sys
    rows=json.loads(Path(sys.argv[1]).read_text())
    moves,kids,top,costs,res=inspect(rows)
    print(f'{len(rows)} recursive tasks, {sum(map(len,kids))} child transfers')
    print('initial costs:',[v[top] for v in costs])
    print('residual identity B r = -r verified, with zero tower component')
