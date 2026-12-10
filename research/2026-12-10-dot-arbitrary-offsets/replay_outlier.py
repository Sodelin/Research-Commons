from collections import Counter
from itertools import combinations_with_replacement

def check(rows, target):
    assert len({r for r,a,b in rows}) == len(rows)
    successors = {}
    indegrees = Counter()
    profile = Counter()
    for r, a, b in rows:
        assert a != b and r + b not in successors
        successors[r+b] = r+a
        indegrees[r+a] += 1
        profile[a] += 1
        profile[b] -= 1
    assert set(indegrees) == set(successors) and all(i == 1 for i in indegrees.values())
    start = next(iter(successors))
    c, n = successors[start], 1
    while c != start:
        c, n = successors[c], n+1
        assert n <= len(rows)
    assert n == len(rows) and {k:v for k,v in profile.items() if v} == target

def fixed(t,m):
    r, rows = 0, []
    def edge(a,b):
        nonlocal r
        rows.append((r,a,b)); r += 1
    edge(2,t)
    for _ in range(m-1):
        edge(2,1); edge(t,1); r += t-3; edge(0,t)
    edge(t,1); r += t-2; edge(0,1)
    assert len(rows) == 3*m
    check(rows, {0:m,1:-2*m,2:m})

def sorted_outlier(a,b,t):
    r, rows = 0, []
    m = len(a)
    pairs = list(zip(a[:-1],[t]*(m-1)))+[(a[-1],b[0])]+[(t,x) for x in b[1:]]
    for j,(x,y) in enumerate(pairs):
        rows.append((r,x,pairs[j-1][1])); r += x-y
    assert r == 0
    check(rows, dict(Counter(a)) | {k:-v for k,v in Counter(b).items()})
    e = max(sum(b[m-i-1:])-sum(a[:i]) for i in range(m))
    assert max(a+b) <= e <= sum(a)
    return e

if __name__ == "__main__":
    for t in range(4,65):
        for m in range(1,70):
            fixed(t,m)
    count = 0
    for m in range(2,7):
        d = {}
        for a in combinations_with_replacement(range(8),m):
            d.setdefault(sum(a),[]).append(a)
        for group in d.values():
            for j,a in enumerate(group):
                for b in group[:j]:
                    if set(a).isdisjoint(b):
                        e = max(sum(b[m-i-1:])-sum(a[:i]) for i in range(m))
                        sorted_outlier(a,b,e+1)
                        count += 1
    print(f"fixed windows=4209; sorted windows={count}; all pass")
