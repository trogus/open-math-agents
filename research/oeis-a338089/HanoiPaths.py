"""Directed four-peg Hanoi. Edge labels are clockwise source pegs."""
from collections import deque


def moves(state, n):
    occupied = 0
    for i in range(n):
        p = (state >> (2*i)) & 3
        q = (p+1)%4
        if not occupied & ((1<<p)|(1<<q)):
            yield state+((q-p)<<(2*i)),i,p
        occupied |= 1<<p
        if occupied==15:
            return


def shortest(n, dest=3):
    size=4**n
    # The moving disk plus one records the parent without storing full paths.
    parent=bytearray(size)
    parent[0]=255
    goal=(size-1)//3*dest
    queue=deque([0])
    while queue and not parent[goal]:
        x=queue.popleft()
        for y,i,p in moves(x,n):
            if not parent[y]:
                parent[y]=i+1
                queue.append(y)
    x=goal
    path=[]
    while x:
        i=parent[x]-1
        q=(x>>(2*i))&3
        p=(q-1)%4
        path.append((i,p))
        x+=((p-q)<<(2*i))
    return path[::-1]


def minimum_small_moves(n,dest=3):
    from array import array
    size=4**n
    dist=array('i',[-1])*size
    dist[0]=0
    goal=(size-1)//3*dest
    queue=deque([0])
    while queue:
        x=queue.popleft()
        if x==goal:
            return dist[x]
        for y,i,p in moves(x,n):
            d=dist[x]+(i==0)
            if dist[y]==-1 or d<dist[y]:
                dist[y]=d
                if i==0:
                    queue.append(y)
                else:
                    queue.appendleft(y)


def layered(word):
    layers=[]
    for source in word:
        if layers and (layers[-1][0]-source)%2==0:
            layers[-1].append(source)
        else:
            layers.append([source])
    return [tuple(sorted(x)) for x in layers]


def extend(word,dest=3):
    position=0
    result=[]
    for source in word:
        while position in (source,(source+1)%4):
            result.append(position)
            position=(position+1)%4
        result.append(source)
    while position!=dest:
        result.append(position)
        position=(position+1)%4
    return result


def lift_layers(word,dest):
    p=0
    result=[]
    for layer in layered(word):
        for edge in sorted(layer,key=lambda e:p in (e,(e+1)%4)):
            while p in (edge,(edge+1)%4):
                result.append(p)
                p=(p+1)%4
            result.append(edge)
    while p!=dest:
        result.append(p)
        p=(p+1)%4
    return result


if __name__=='__main__':
    import sys
    from collections import Counter
    for n in range(1,int(sys.argv[1])+1):
        path=shortest(n)
        counts=Counter(i for i,p in path)
        projection=[p for i,p in path if i>0]
        print(n,len(path),[counts[i] for i in reversed(range(n))],
              'greedy lift length',len(extend(projection)),flush=True)
        print('largest four',layered([p for i,p in path if i>=n-4]),flush=True)
