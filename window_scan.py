"""Offline experiment for the two-frequency window on squarefree discriminants.

Run: python3 window_scan.py [upper_bound]. Only the trigonometric sums use floats.
"""
from collections import Counter
from functools import lru_cache
from math import cos, gcd, isqrt, pi, prod
import sys


@lru_cache(None)
def roots(u, parity):
    buckets = [[] for _ in range(u)]
    for r in range(parity, 2*u, 2):
        buckets[r*r % u].append(r)
    return buckets


def measure(d, start=13):
    k = isqrt(d)
    count = hits = positive_terms = 0
    first = second = 0.
    for u in range(start, k//2+1, 2):
        for r in roots(u, 1-d%2)[d%u]:
            # x is the largest representative not exceeding k.
            x = k - (k-r) % (2*u)
            hits += x >= k-u+2
            phase = (2*r-2*k-2+u) % (4*u)
            t = cos(pi*phase/(2*u))
            count += 1
            first += t
            second += 2*t*t-1
            positive_terms += t > .25+1.e-12
    return count, .75*first, .5*second, hits, positive_terms


def full_witness(d):
    k = isqrt(d)
    for x in range(k+1):
        for y in range(x, k+1):
            m = x*x+y*y-d
            if m >= 0 and isqrt(m)**2 == m:
                return (x,y,isqrt(m))
    return None


def squarefree_sieve(bound):
    flags = bytearray([1])*(bound+1)
    for j in range(2, isqrt(bound)+1):
        q = j*j
        flags[q::q] = bytes(bound//q)
    return flags


def sign(value, tol):
    return '+' if value > tol else '-' if value < -tol else '~0'


def geometric_witness(d):
    k = isqrt(d)
    for u in range(k if k%2 else k-1, 0, -2):
        for r in roots(u, 1-d%2)[d%u]:
            x = k-(k-r)%(2*u)
            if x >= k+1-u:
                v = (d-x*x)//u
                return (x,(v+u)//2,(v-u)//2)
    return None


def coprime_crt(d, u, factors):
    assert prod(factors) == u and gcd(u,d) == 1
    k = isqrt(d)
    e = 1-d%2
    coeffs = []
    for h in (1,2):
        local = []
        for q in factors:
            a = next(i for i in range(q) if (i*i-d)%q == 0)
            local.append(2*cos(2*pi*((h*a*pow(2*u//q,-1,q))%q)/q))
        coeffs.append((-1)**(e*h)*prod(local)*cos(pi*h*(2*k+2-u)/(2*u)))
    rr = roots(u,e)[d%u]
    direct = [sum(cos(pi*h*(2*r-2*k-2+u)/(2*u)) for r in rr) for h in (1,2)]
    assert all(abs(x-y)<1.e-10 for x,y in zip(coeffs,direct))
    return rr, coeffs, [r for r in rr if (k-r)%(2*u)<=u-2]


def experiment(bound):
    flags = squarefree_sieve(bound)
    stats, examples = Counter(), {}
    for d in range(26**2, bound+1):
        if not flags[d] or (d-isqrt(d)**2)%4 != 2:
            continue
        n, a, b, hits, terms = measure(d)
        score = n/4+a+b
        improved = n/2+a/.75+b
        tol = 1.e-10*(n+1)
        if hits:
            key = 'window_hit'
        else:
            geom = geometric_witness(d)
            full = full_witness(d)
            assert bool(geom) == bool(full)
            key = ('no_roots' if not n else 'no_hit')+('_represented' if full else '_absent')
        row = (key, sign(score,tol), sign(improved,tol))
        stats[row] += 1
        examples.setdefault(row,d)
        if not terms and hits:
            stats['hit_but_no_positive_original_term',] += 1
    for key in sorted(stats):
        print(*key, stats[key], examples.get(key,''))
    for d in (2578,2746,5119,5371):
        rr, (h1,h2), hit = coprime_crt(d,21,[3,7])
        print(f'CRT d={d} roots={rr} hits={hit} C1={.75*h1:.6f} C2={.5*h2:.6f}')
    for d in dict.fromkeys([443,271803,1295,10000019, *examples.values()]):
        n,a,b,hits,terms=measure(d)
        print(f'd={d} N={n} C0={n/4:.6f} C1={a:.6f} C2={b:.6f} '
              f'P={n/4+a+b:.6f} P0={n/2+a/.75+b:.6f} H={hits} '
              f'positive_terms={terms} H3={measure(d,3)[3]}',
              'witness='+str(full_witness(d)) if not hits else '')


if __name__ == '__main__':
    experiment(int(sys.argv[1]) if len(sys.argv)>1 else 200000)
