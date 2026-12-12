"""Exact checks of the two-parameter identities, using only Python integers."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb

N = 11
L = 2 * N + 2


def generate(n):
    if n == 0:
        yield (), 0, 0, 0
        return
    for t, k, a, d in generate(n - 1):
        for r in range(d, n):
            f = d
            high = False
            for x in reversed(t):
                if x >= r:
                    high = True
                elif high and x >= f:
                    f = x + 1
            yield (r,) + tuple(x + (x >= r) for x in t), k + r, (a + 1 if f else 0), f


def brute(n):
    for t in permutations(range(n)):
        if any(w < y < x < z for w, x, y, z in combinations(t, 4)):
            continue
        a = d = 0
        for i, j, k in combinations(range(n), 3):
            if t[j] < t[i] < t[k]:
                a = max(a, i + 1)
                d = max(d, t[j] + 1)
        yield t, sum(x > y for x, y in combinations(t, 2)), a, d


def add(p, q, shift=0, factor=1):
    out = Counter(p)
    for i, x in q.items():
        out[i + shift] += factor * x
    return out


@cache
def G(h, w):
    if min(h, w) < 0:
        return Counter()
    if min(h, w) == 0:
        return Counter({0: 1})
    return add(G(h, w-1), G(h-1, w), w)


def B(i, j):
    if min(i, j) == 0:
        return G(0, 0)
    return add(G(i-1, j), G(i, j-1))


@cache
def parts(i):
    p = Counter({0: 1})
    for x in range(1, i+1):
        for t in range(x, L+1):
            p[t] += p[t-x]
    return p


def prod(p, q):
    a = Counter()
    for x, u in p.items():
        for y, v in q.items():
            if x + y <= L:
                a[x+y] += u * v
    return a


def partitions(total, cap):
    if not total:
        yield ()
        return
    for first in range(min(total, cap), 0, -1):
        for tail in partitions(total-first, first):
            yield (first,) + tail


@cache
def marks(bound):
    if bound == -1:
        return Counter({k: -x for k, x in parts(L).items()})
    out = Counter()
    for k in range(N+1):
        for t in partitions(k, k):
            v = t + (0,) * (bound+1)
            out[k] += sum(all(v[h] + h + 1 >= v[j] + j for j in range(h+1, bound+1))
                          for h in range(bound))
    return out


def run():
    H, E = Counter(), Counter()
    for n in range(N+1):
        if n <= 8:
            assert set(generate(n)) == set(brute(n))
        records = Counter()
        for t, k, a, d in generate(n):
            records[a, d, k, t[0] if t else -1, t.index(0) if t else -1] += 1
        for (a, d, k, x, y), v in records.items():
            for i in range(a, N+2):
                for j in range(d, N+2):
                    H[n,i,j,k] += v
                    if x > j and y > i and min(i,j) >= 1:
                        E[n,i,j,k] += v
                        assert k >= 2*n-4
        print('n',n,'total',sum(records.values()),flush=True)
    high = N + 1
    d_count = c_count = rec_count = reduced_count = 0
    for n in range(1,N+1):
        for i in range(N+2):
            for j in range(N+2):
                target = prod(parts(L),B(i,j))
                for k in range(2*n-6-max(i,j) if i*j else 2*n-4):
                    d = H[n,i,j,k] - H[n-1,i,j,k]
                    assert d == 2*target[k-n+1], ('D', n,i,j,k,d)
                    d_count += 1
                for k in range(n-2):
                    assert H[n,i,j,k] == H[n-1,i,j,k]
                if min(i, j) >= 1 and max(i, j) < n:
                    for k in range(comb(n,2)+1):
                        v = H[n-1,0,0,k]+E[n,i,j,k]
                        v += sum(H[n-1,i-1,a,k-a] for a in range(1,j+1))
                        v += sum(H[n-1,b,j-1,k-b] for b in range(1,i+1))
                        v -= sum(H[n-2,b-1,a-1,k-a-b+1] for a in range(1,j+1)
                                 for b in range(1,i+1))
                        assert v == H[n,i,j,k], ('rec',n,i,j,k,v,H[n,i,j,k])
                        rec_count += 1
            if n < N and i >= 2:
                f = add(add(Counter(), parts(i-1), 0, 2), parts(i-1), 1)
                g = prod(parts(L), add(f,parts(i),1,2))
                for k in range(2*n-4-i):
                    d = H[n+1,i,high,k]-H[n,i,high,k]
                    assert d == g[k-n+1], ('C',n,i,k,d,g[k-n+1])
                    c_count += 1
            if 3 <= n < N and i >= 2:
                u = min(i, n-1)
                b = n-u-2
                f = add(add(Counter(), parts(u-1), 0, 2), parts(u-1), 1)
                g = prod(parts(L), add(f,parts(u),1,2))
                h = add(parts(L),parts(L),1,-1)
                h = add(add(h,marks(b+1),1),marks(b),0,-1)
                d_pred = add(g,prod(parts(u-2),h))
                for k in range(2*n-6):
                    d = H[n+1,i,high,k]-H[n,i,high,k]
                    assert d == d_pred[k-n+1], ('reduction',n,i,k,d,d_pred[k-n+1])
                    reduced_count += 1
    print('Verified (10) for',reduced_count,'coefficients.')
    print('Verified (1), (2), (7) for',d_count,c_count,rec_count,'coefficients, respectively.')


if __name__=='__main__':
    run()
