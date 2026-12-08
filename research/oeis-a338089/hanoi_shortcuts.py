"""Optimize free smaller disks along a compressed cyclic Hanoi move sequence."""
from collections import deque
from itertools import product
import json
from pathlib import Path

import numpy as np

from HanoiPaths import moves
from hanoi_certificate import canonical, inspect


def encode(pegs):
    return sum(p << (2 * i) for i, p in enumerate(pegs))


def geometry(width):
    pairs = [[encode(pegs) for pegs in product(((e + 2) % 4, (e + 3) % 4), repeat=width)]
             for e in range(4)]
    states = sorted(set().union(*pairs))
    pos = {state: j for j, state in enumerate(states)}
    gates = [[pos[state] for state in gate] for gate in pairs]

    distances = []
    for start in states:
        queue = deque([start])
        dist = [-1] * (4**width)
        dist[start] = 0
        while queue:
            x = queue.popleft()
            for y, _, _ in moves(x, width):
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    queue.append(y)
        distances.append([dist[x] for x in states])
    points = [tuple((s >> (2*i)) & 3 for i in range(width)) for s in states]
    perms = {(sign, k): [pos[encode((sign*p+k)%4 for p in t)] for t in points]
             for sign in (1,-1) for k in range(4)}
    return np.array(distances), gates, perms


def compile_rules(rows):
    ids = {(r['from'],r['to']): i for i,r in enumerate(rows)}
    program = []
    for row in rows:
        a,b = row['from'],row['to']
        stops = [a[1:]+a[-2], *row['park'], b[1:]+b[-2]]
        children = []
        for u,v in zip(stops,stops[1:]):
            x,y = canonical(u,v)
            j = ids[x,y]
            for sign,k in product((1,-1),range(4)):
                def change(t):
                    return ''.join(str((sign*int(p)+k)%4) for p in t)
                if (change(u),change(v)) == ((x,y) if sign==1 else (y,x)):
                    children.append((j,sign,k))
                    break
            else:
                raise ValueError((u,v))
        program.append((int(a[0]),children))
    return program


def update(tables, program, gates, perms):
    all_points = list(range(len(tables[0])))
    result = []
    for origin,children in program:
        current = None
        left = all_points
        for u,(j,sign,k) in enumerate(children):
            right = all_points if u+1==len(children) else gates[(origin+u)%4]
            f = perms[sign,k]
            mat = tables[j] if sign==1 else tables[j].T
            block = mat[np.ix_([f[i] for i in left],[f[i] for i in right])]
            if current is None:
                current = block
            else:
                current = np.min(current[:,:,None]+block[None,:,:], axis=1)
            left = right
        result.append(current)
    return np.stack(result)


def run(width, limit):
    rows = json.loads(Path(__file__).with_name('hanoi_rules.json').read_text())
    moves_per_row, children, top, _, _ = inspect(rows)
    dist, gates, perms = geometry(width)
    program = compile_rules(rows)
    lengths = [0]*len(rows)
    for _ in range(width):
        lengths = [d+sum(lengths[c] for c in cs) for d,cs in zip(moves_per_row,children)]
    tables = np.stack([dist-v for v in lengths])
    # Once a table value (with all its entries) repeats, determinism proves the cycle.
    import hashlib
    seen = {}
    for h in range(limit+1):
        delta = int(tables[top,0,-1])
        if delta != 0:
            return 'difference', h, delta
        key = hashlib.sha256(tables.tobytes()).digest()
        if key in seen:
            old, old_table = seen[key]
            assert np.array_equal(old_table,tables)
            return 'cycle', old, h
        seen[key] = h,tables.copy()
        tables = update(tables,program,gates,perms)
    return 'range',limit


if __name__=='__main__':
    import sys
    for arg in sys.argv[1:]:
        width = int(arg)
        print(width,run(width,40),flush=True)
