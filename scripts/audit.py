#!/usr/bin/env python3
"""Independent integer and rational checks for the larger mask and the ternary clock."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod
import json

rows = [(70,192),(73,192),(118,192),(121,192),(28,288),(124,288),(163,288),(259,288),
        (25,384),(190,384),(193,384),(358,384),(22,576),(214,576),(361,576),(553,576)]


def sites(n):
    return n, n+1, 3*n+1, 3*n+2


def v(n, p=3):
    assert n != 0
    j = 0
    while n % p == 0:
        n //= p
        j += 1
    return j


def support():
    labels = []
    for r, T in rows:
        assert (T-1-r, T) in rows
        den = [2**v(x, 2) for x in sites(r)]
        assert prod(den) == 8
        for n, d, b in zip(sites(r), den, (1,1,3,3)):
            assert n % d == b*T % d == 0
            assert gcd(n//d, 6) == 1 and (b*T//d) % 6 == 0
            labels.append((n//d, b*T//d))
    for (a,b),(c,d) in combinations(labels,2):
        assert (a-c) % gcd(b,d)
    A = [n for n in range(1152) if any(n%T==r for r,T in rows)]
    assert len(A) == 60 and A == [1151-x for x in reversed(A)]
    assert sum(1152//T for r,T in rows) == len(A)
    seen = set()
    for j in range(25):
        for r in A:
            for a in sites(1152*j+r):
                a //= 2**v(a,2)
                assert a % 3 and a not in seen
                seen.add(a)
    totals = {}
    for P in [(5,), (7,), (11,), (13,), (5,7,11,13)]:
        M = prod(P)
        total = sum(gcd(prod(sites(1152*j+r)), M)==1 for j in range(M) for r in A)
        assert total == 60*prod(p-4 for p in P)
        old = F(1,132)*prod(1-F(4,p) for p in P if p!=11)
        assert F(total,1152*M) / old == F(35 if 11 in P else 55,8)
        totals[str(M)] = total
    return dict(base_residues=A, labels_seen=len(seen), disjoint_pairs=2016, sieved_counts=totals)


def exact(h, k):
    """Integrate the minimum in Lemma 4.2 by splitting cylinders one digit at a time."""
    q = gcd(k-h,k+h)
    a, b = (k-h)//q, (k+h)//q
    w = v(a), v(b), v(b), v(a)
    sites = 0,h,k,k+h

    def cell(r, d, p):
        # Conditional mean on J = r mod p, with p = 3**d.
        free = [i for i,x in enumerate(sites) if (r+x)%p==0]
        known = [i for i in range(4) if i not in free]
        if known:
            m = min(w[i]+v(r+sites[i]) for i in known)
            total = sum(v(r+sites[i]) for i in known)
            if not free:
                return F(3)**(4*m-total)
            if len(free)==1 and d+w[free[0]] >= m:
                # The remaining factor is the norm of p times a Haar variable.
                return F(3)**(4*m-total-d)*F(3,4)
        return sum(cell(r+p*j,d+1,3*p) for j in range(3))/3

    return cell(0,0,1)


def closed(h, k):
    s, t = v(h), v(k)
    l = min(s,t)
    if s == t:
        r = max(v(k-h),v(k+h))-s
        y = F(5,6)*(3**r-1)
    else:
        y = F(5,13)*(1-F(1,27)**abs(t-s))
    return 1+(y-1)/3**l


def spectrum():
    counts = dict(same=0, different=0, parity_zero=0, large_depth=0)
    pairs = {(h,k) for h in range(1,49) for k in range(-144,145) if k and abs(k)!=h}
    for r in (4,8,13,21,30):
        for h in (1,2,3,4,27,54):
            pairs.update((h,3**r+j) for j in (0,-h,h))
    for h,k in sorted(pairs):
        q = gcd(k-h,k+h)
        a,b = (k-h)//q, (k+h)//q
        assert exact(h,k)==closed(h,k), (h,k)
        s, t = v(h), v(k)
        counts['same' if s==t else 'different'] += 1
        counts['large_depth'] += max(v(k-h),v(k+h),v(k)) >= 8
        N = 2*h//3**s
        g = gcd(k-h,N)
        gate = (k-h) % (2**(v(h,2)+1)) != 0
        assert gate == (a%2==1 and b%2==1)
        assert q == 3**min(s,t) * g
        if not gate:
            counts['parity_zero'] += 1
        if s == t:
            main = F(5,18)*3**(2*s)*g**4*(3**v(k-h)+3**v(k+h))
            rem = F(q**4,3)*(1-F(8,3)*F(1,3)**s)
            assert F(q**4,3)*closed(h,k) == main + rem
    assert closed(1,2)/27 == F(5,81)
    return dict(pairs=len(pairs), **counts)


def weights(h):
    s = v(h)
    N = 2*h//3**s
    W = [gcd(k-h,N)**4 if (k-h) % 2**(v(h,2)+1) else 0 for k in range(N)]
    B = [gcd(k-h,k+h)**4 if (k-h) % 2**(v(h,2)+1) else 0 for k in range(2*h)]
    return dict(ternary_per_log3=str(F(10,27)*3**(2*s)*F(sum(W),N)),
                baseline=str(F(sum(B),6*h)))


if __name__ == '__main__':
    print(json.dumps(dict(support=support(), clock=spectrum(),
                          coefficients={h:weights(h) for h in range(1,13)}), indent=2))
