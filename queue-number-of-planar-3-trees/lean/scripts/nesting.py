"""Look for sharp examples for lem:nesting by interleaving small rainbows.
A diagnostic only. The Lean proofs use no result from this script.
"""
from itertools import combinations
from functools import lru_cache

def merge(left, right):
    n = len(left) + len(right)
    for slots in combinations(range(n), len(right)):
        order = list(left)
        for i, x in zip(slots, right):
            order.insert(i, x)
        yield tuple(order)

def valid(r, order):
    pos = {v: i for i,v in enumerate(order)}
    y = pos[None]
    edges = [(min(y,i),max(y,i)) for i in range(len(order)) if i != y]
    for v in order:
        if v is not None and v[1] < r:
            edges.append((pos[v],pos[v[0],2*r-1-v[1]]))
    @lru_cache(None)
    def height(l,h):
        return max((1+height(a,b) for a,b in edges if l<a and b<h),default=0)
    return height(-1,len(order)) <= r

def search(r):
    def add(order,slots):
        if not slots:
            return order
        j = slots[0]
        y = order.index(None)
        for l in merge(order[:y],[(j,i) for i in range(j)]):
            for h in merge(order[y+1:],[(j,i) for i in range(j,2*r)]):
                attempt = l+(None,)+h
                if valid(r,attempt):
                    answer = add(attempt,slots[1:])
                    if answer:
                        return answer
        return None
    return add((None,),[r]+[r+i*s for i in range(1,r+1) for s in (-1,1)])

if __name__ == '__main__':
    for r in (1,2):
        example = search(r)
        if example:
            print('r =',r,'  y at',example.index(None))
            for j in range(2*r+1):
                print([(example.index((j,i)),example.index((j,2*r-1-i))) for i in range(r)])
        else:
            print('no example for',r)
