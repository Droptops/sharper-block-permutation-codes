#!/usr/bin/env python3
"""Exact finite checks for fixed-point counts of block permutations."""
from itertools import permutations, product
from collections import Counter
from math import comb, factorial
from fractions import Fraction

CASES = [(2,1),(3,1),(4,1),(5,1),(6,1),(3,2),(3,3),(4,2),(4,3),(5,2)]

def convolve(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out

def check(m, r):
    n = m*r
    counts = [sum(i == x for i, x in enumerate(p)) for p in permutations(range(m))]
    brute = Counter(sum(t) for t in product(counts, repeat=r))
    total = factorial(m)**r
    assert sum(brute.values()) == total
    derangements = [1, 0]
    for j in range(2, m+1):
        derangements.append((j-1)*(derangements[-1]+derangements[-2]))
    coeff = [comb(m, j)*derangements[m-j] for j in range(m+1)]
    predicted = [1]
    for _ in range(r):
        predicted = convolve(predicted, coeff)
    assert all(brute[k] == v for k,v in enumerate(predicted))
    for k in range(n+1):
        moment = Fraction(sum(comb(j,k)*v for j,v in brute.items() if j>=k), total)
        expected = sum(
            (Fraction(1,1) / product_factorial(js)
             for js in product(range(m+1), repeat=r) if sum(js) == k),
            Fraction(0,1))
        assert moment == expected
        tail = Fraction(sum(v for j,v in brute.items() if j>=k), total)
        assert tail <= moment <= Fraction(r**k,factorial(k))
    # Exact polynomial MGF, with rational t, versus the product of finite exp series.
    for t in (Fraction(0), Fraction(1,2), Fraction(1), Fraction(2)):
        mgf = sum((1+t)**j * v for j, v in brute.items()) / total
        series = sum(t**j/factorial(j) for j in range(m+1))
        assert mgf == series**r
    print(f"m={m}, r={r}, arrangements={total:,}: distribution, every factorial moment, tail and MGF verified")
    return total

def product_factorial(js):
    result = 1
    for j in js:
        result *= factorial(j)
    return result

if __name__ == "__main__":
    total = sum(check(m,r) for m,r in CASES)
    assert total == 29924
    print(f"All {len(CASES)} configurations passed; {total:,} arrangements.")
