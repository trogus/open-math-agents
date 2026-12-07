"""Necessary fixed run blocks from the projective reduction modulo a prime."""

from functools import lru_cache


@lru_cache(maxsize=None)
def first_hits(n, s, p, e, sign, start):
    q = p**e
    cap = s//q
    scale = sign*pow(n//q,-1,p)
    hits = []

    def visit(x,left,right,path):
        if x == 0:
            hits.append(tuple(q*t for t in path))
            return
        inverse = 0 if x==p else pow(x,-1,p)
        for t in range(1,cap-left+1):
            visit((inverse+t*scale)%p,right,left+t,path+(t,))
    visit(start,0,0,())
    return hits


def placements(n, s, p, e, u, v, r):
    """One of the returned assignments must hold in any actual returning word."""
    q=p**e
    plus = u%p==0
    minus = v%p==0
    if not plus and not minus and r<=2*(s//q):
        # The entire word could be heavy. Ignore this prime instead of
        # forcing a zero-direction test for a nonsingular reduced product.
        return [()]
    sign = -1 if minus else 1
    out=set()
    for a in first_hits(n,s,p,e,sign,p):
        if sign==-1:
            a=a[::-1]
        for j in range(r-len(a)+1):
            out.add(tuple(enumerate(a,j)))
    prefix=first_hits(n,s,p,e,1,1) if not minus else []
    suffix=first_hits(n,s,p,e,-1,1) if not plus else []
    if plus:
        out.update(tuple(enumerate(a)) for a in prefix if len(a)<=r)
    elif minus:
        out.update(tuple(enumerate(a[::-1],r-len(a))) for a in suffix if len(a)<=r)
    else:
        for a in prefix:
            for z in suffix:
                # If there is no interior zero, the two heavy blocks are
                # separated by at least one nonheavy run.
                if len(a)+len(z)<r:
                    out.add(tuple(enumerate(a))+tuple(enumerate(z[::-1],r-len(z))))
    return sorted(out)


def constrained_templates(n,s,u,v,r,primes,work_limit=200000):
    """Return a covering by run templates, retaining a superset at the work limit."""
    constraints=[]
    for p,e in primes:
        if s//(p**e)>5:
            continue
        options=placements(n,s,p,e,u,v,r)
        if not options:
            return []
        if options!=[()]:
            constraints.append(options)
    constraints.sort(key=len)
    templates={tuple([0]*r)}
    work=0
    for options in constraints:
        if len(templates)*len(options)+work > work_limit:
            # Dropping a condition keeps a superset. Use the checked
            # templates from the previous stage for an exact search.
            break
        new=set()
        for old in templates:
            for assignment in options:
                work+=1
                merged=list(old)
                for j,a in assignment:
                    if merged[j] and merged[j]!=a:
                        break
                    merged[j]=a
                else:
                    if all(sum(a or 1 for a in merged[j::2])<=s for j in (0,1)):
                        new.add(tuple(merged))
        templates=new
        if not templates:
            break
    return sorted(templates)


def extreme(template,s,early_upper):
    a=[x or 1 for x in template]
    for parity in (0,1):
        left=s-sum(a[parity::2])
        if left<0:
            return None
        if left:
            indices=[j for j in range(parity,len(a),2) if not template[j]]
            if not indices:
                return None
            first = early_upper == (parity == 0)
            a[indices[0] if first else indices[-1]]+=left
    return a


def ending(n,runs):
    prev,scaled=1,n
    for a in runs:
        val=a*prev+scaled
        scaled=n*n*prev
        prev=val
    other=scaled//n
    return (prev,other) if len(runs)%2 else (other,prev)


def brackets(n,s,u,v,template):
    left=extreme(template,s,True)
    right=extreme(template,s,False)
    if left is None or right is None:
        return False
    x0,y0=ending(n,left)
    x1,y1=ending(n,right)
    goal=n**len(template)*u
    return x0*v<=goal<=x1*v and y1*v<=goal<=y0*v
