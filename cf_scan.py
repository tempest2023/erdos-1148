"""Enumerate all reduced states for squarefree d = 2 or 3 mod 4. No floats."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
import sys


@lru_cache(maxsize=None)
def divisors(n):
    small, large = [], []
    for a in range(1, isqrt(n) + 1):
        if n % a == 0:
            small.append(a)
            if a * a < n:
                large.append(n // a)
    return small + large[::-1]


def packet(d):
    k = isqrt(d)
    states = set()
    for p in range(1, k + 1):
        product = d - p*p
        for a in divisors(product):
            q = product // a
            if abs(a-q) < 2*p:
                assert gcd(gcd(a, 2*p), q) == 1
                states.add((a, p, q))

    successor, digits = {}, {}
    band_hit = False
    for a, p, q in states:
        h = (k+p) // a
        successor[a,p,q] = (q+2*h*p-h*h*a, h*a-p, a)
        digits[a,p,q] = h
        if (d < (a+p)**2 and 2*a-p > 0 and d < (2*a-p)**2
                and (3*a-2*p)**2 < 4*d):
            band_hit = True
    assert states and set(successor.values()) == states
    remaining = states.copy()
    cycles = []
    while remaining:
        initial = next(iter(remaining))
        state = initial
        word = []
        while state in remaining:
            remaining.remove(state)
            word.append(digits[state])
            state = successor[state]
        assert state == initial
        cycles.append(word)
    one_one = any(any(h == 1 and word[(i+1) % len(word)] == 1
                      for i,h in enumerate(word)) for word in cycles)
    parity_word = any(len(word)%2 == 1 or
                      (any(h%2 for h in word[::2]) and any(h%2 for h in word[1::2]))
                      for word in cycles)
    witnesses = [(p, (a+q)//2, (a-q)//2) for a,p,q in states if a%2 and q%2]
    assert one_one == band_hit
    assert not one_one or parity_word
    assert not parity_word or witnesses
    return cycles, one_one, parity_word, witnesses


def direct(d):
    k = isqrt(d)
    for x in range(k+1):
        for y in range(x, k+1):
            z2 = x*x+y*y-d
            if z2 >= 0 and isqrt(z2)**2 == z2:
                return True
    return False


def run(limit):
    flags = bytearray([1])*(limit+1)
    for j in range(2, isqrt(limit)+1):
        flags[j*j::j*j] = bytes(limit//(j*j))
    counts = Counter()
    extremes = {}
    for d in range(2, limit+1):
        if not flags[d] or d%4 not in (2,3):
            continue
        cycles, seen, parity, witnesses = packet(d)
        status = '11' if seen else 'odd-place' if parity else 'other' if witnesses else 'absent'
        counts['all',status] += 1
        if (d-isqrt(d)**2)%4 == 2:
            counts['hard',status] += 1
            if status != '11':
                extremes[status] = d
        if not seen:
            assert bool(witnesses) == direct(d)
    print('limit',limit, 'counts', sorted(counts.items()), 'last hard examples', extremes)
    for d in dict.fromkeys([7, 70, 443, *extremes.values()]):
        words, hit, parity, witnesses = packet(d)
        canonical = sorted(min(w[i:]+w[:i] for i in range(len(w))) for w in words)
        print(d, 'word hit', hit, 'parity criterion', parity, 'cycles',canonical,
              'witness', min(witnesses) if witnesses else None)


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 10000)
