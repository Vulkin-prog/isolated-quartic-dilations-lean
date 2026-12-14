#!/usr/bin/env python3
"""Check two phases of the proposed h=1 expansion by truncated Fourier sums. Requires NumPy."""
import json
from math import log, pi

import numpy as np


def power3(a):
    out = np.ones_like(a)
    for r in range(1,17):
        ok = a % (3**r) == 0
        if not ok.any():
            break
        out[ok] *= 3
    return out


def check():
    K = 3**16-1
    ds = [m*3**r for r in (3,5,7,9) for m in (1,2)]
    ans = dict.fromkeys(ds, 0.0)
    # At h=1 parity leaves exactly the positive even frequencies.
    for start in range(2, K+1, 500000):
        k = np.arange(start,min(start+500000,K+1),2,dtype=np.int64)
        u = power3(k)
        r = np.maximum(power3(k-1),power3(k+1))
        E = np.where(u==1, (5/6)*(r-1), (5/13)*(1-u.astype(float)**-3))
        k2 = k.astype(float)**2
        k2rho = (E/3)*k2/(k2-1)**2
        for d in ds:
            ans[d] += float((k2rho*(2*np.sin((pi/d)*(k%d))**2)).sum())
    rows = []
    for d, value in ans.items():
        L = log(d,3)
        v = value*d/pi**2 - (5/27)*L
        expected = 1/48 + (5/27)*(-1 if d%2 else 1/2-log(2,3))
        # On D < k <= 2D with D >= K, k² rho(k) <=
        # (3^v(k-1)+3^v(k+1))/(3*k²).
        # Sum_{n<=3D} 3^v(n) <= 3D*(1+(2/3)*log_3(3D)).
        # Use 1-cos <= 2, then sum over D=2^j K.
        trunc = 8*d/(pi**2*K)*(1+(2/3)*(log(3*K,3)+log(2,3)))
        rows.append(dict(denominator=d,after_leading=round(v,10),predicted=round(expected,10),
                         difference=round(v-expected,10),upper_tail_bound=round(trunc,10)))
    for row in rows[-2:]:
        assert abs(row['difference']) < .005
    return dict(h=1, cutoff=K, frequencies=K//2, normalization='increment/(8*pi^4*delta) - 5/27*log_3(1/delta)',
                note='The analytic tail bound does not include floating-point error.', rows=rows)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
