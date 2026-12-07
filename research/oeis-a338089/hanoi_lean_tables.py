"""Emit Lean data for the physical orientations of the independently checked rules."""
import json
from pathlib import Path
from hanoi_certificate import canonical,inspect,tail


def orient(row,a,b):
    ca,cb=row['from'],row['to']
    for s in (1,-1):
        for k in range(4):
            def f(t):
                return ''.join(str((s*int(x)+k)%4) for x in t)
            if (f(ca),f(cb))==((a,b) if s==1 else (b,a)):
                v=[f(t) for t in row['park']]
                return v if s==1 else v[::-1]
    raise ValueError((a,b))


def data(rows):
    _,_,top,costs,r=inspect(rows)
    canon={(row['from'],row['to']):j for j,row in enumerate(rows)}
    todo=[('0000000','3333333')]
    pairs=[]
    kids=[]
    ids={todo[0]:0}
    for a,b in todo:
        c=canon[canonical(a,b)]
        park=orient(rows[c],a,b)
        stops=[tail(a),*park,tail(b)]
        nextids=[]
        for z in zip(stops,stops[1:]):
            if z not in ids:
                ids[z]=len(todo)
                todo.append(z)
            nextids.append(ids[z])
        pairs.append((a,b,c))
        kids.append(nextids)
    return pairs,kids,costs,r


def generate():
    rows=json.loads(Path('hanoi_rules.json').read_text())
    pairs,kids,costs,r=data(rows)
    K=len(kids)
    tags=sorted({p for a,b,c in pairs for p in (a,b)})
    tag={t:i for i,t in enumerate(tags)}
    def numarray(values):
        return '#['+','.join(map(str,values))+']'
    with Path('HanoiTables.lean').open('w',encoding='utf-8') as out:
        def w(s):
            print(s,file=out)
        w('import HanoiConstruction\n\nnamespace HanoiCertificate\nopen HanoiConstruction\n')
        w(f'abbrev Task := Fin {K}')
        w('def pegs : Array Pattern := #[')
        w(',\n'.join('  ⟨'+','.join(t)+'⟩' for t in tags)+']')
        w('def pat (i : ℕ) : Pattern := pegs[i]?.getD (tower 0)')
        w('structure Entry where\n  a : ℕ\n  b : ℕ\n  cls : ℕ\n  children : List Task')
        w('def table : Array Entry := #[')
        w(',\n'.join(f'  ⟨{tag[a]},{tag[b]},{c},['+','.join(map(str,js))+']⟩'
                     for (a,b,c),js in zip(pairs,kids))+']')
        w('def entry (i : Task) : Entry := table[i.val]?.getD ⟨0,0,0,[]⟩')
        w('def rules (i : Task) : Rule Task :=\n  ⟨pat (entry i).a, pat (entry i).b, (entry i).children⟩')
        w('def initial : Array (Array ℕ) := #['+',\n'.join(numarray(x) for x in costs)+']')
        w('def values (n : ℕ) (i : Task) : ℕ := ((initial[n]?.getD #[])[(entry i).cls]?).getD 0')
        w('def residuals : Array ℤ := '+numarray(r))
        w('def r (i : Task) : ℤ := residuals[(entry i).cls]?.getD 0')
        w('end HanoiCertificate')
    print(K,'physical orientations;',len(tags),'endpoint patterns')


if __name__=='__main__':
    generate()
