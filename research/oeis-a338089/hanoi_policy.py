"""Extract a finite recursive strategy from the periodic parking calculation."""
from collections import Counter
from functools import lru_cache
from hanoi_periodic import levels


def canonical(a,b):
    def rotate(x,k,sign):
        return tuple((sign*(v-k))%4 for v in x)
    u=rotate(a,a[0],1),rotate(b,a[0],1)
    v=rotate(b,b[0],-1),rotate(a,b[0],-1)
    return min(u,v)


def tail(a):
    return a[1:]+a[-2:-1]


def extract(width=5,base=30):
    dists={}
    for n,d,types in levels(width,base,True):
        if n>=base-2:
            dists[n]=d
    idx={t:i for i,t in enumerate(types)}
    top=(types[0],types[-1])
    @lru_cache(None)
    def pick(a,b,par):
        n=base-1 if (base-1)%2==par else base
        d=dists[n-1]
        p=a[0]
        steps=(b[0]-p)%4
        current={idx[tail(a)]:(0,())}
        for _ in range(steps):
            allowed=[j for j,t in enumerate(types) if all(x in ((p+2)%4,(p+3)%4) for x in t)]
            current={j:min((val+int(d[i,j]),path+(j,)) for i,(val,path) in current.items()) for j in allowed}
            p=(p+1)%4
        val,choices=min((val+int(d[i,idx[tail(b)]]),path) for i,(val,path) in current.items())
        assert val+steps==dists[n][idx[a],idx[b]]
        stations=(tail(a),)+tuple(types[j] for j in choices)+(tail(b),)
        return tuple(canonical(x,y) for x,y in zip(stations,stations[1:])),steps,stations
    todo=[(*canonical(*top),par) for par in (0,1)]
    rules={}
    while todo:
        a,b,p=todo.pop()
        if (a,b,p) in rules:
            continue
        children,steps,stations=pick(a,b,p)
        rules[a,b,p]=steps,children,stations
        todo.extend((x,y,1-p) for x,y in children)
    return rules,canonical(*top),dists,idx


def predict(n):
    a=[0,3,10,21,40,75,134,233,400,683]
    for i in range(10,n+1):
        a.append(a[i-1]+a[i-2]+a[i-3]-2*a[i-5])
    return a


if __name__=='__main__':
    import sys
    base=int(sys.argv[1]) if len(sys.argv)>1 else 30
    rules,top,ds,idx=extract(base=base)
    print("rules",Counter(k[-1] for k in rules),flush=True)
    h=base-2
    v={(a,b):int(ds[h][idx[a],idx[b]]) for a,b,p in rules if p==h%2}
    target=predict(h+2*len(rules)+20)
    for n in range(h+1,len(target)):
        v={(a,b):steps+sum(v[pair] for pair in kids)
           for (a,b,p),(steps,kids,stations) in rules.items() if p==n%2}
        if v[top]!=target[n]:
            print("first different",n,v[top]-target[n],flush=True)
            break
    else:
        print("agrees through",len(target)-1,flush=True)
